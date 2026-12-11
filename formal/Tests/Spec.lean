import Tests.Vectors
import Scheme.Spec

/-!
# The scheme on the vectors of `evm/xmss.py`

The scheme of `Scheme/Spec.lean`, run over Keccak-f[1600], on vectors of the Python signer
`evm/xmss.py`: the seed `80 81 … 9f` and the message `21 22 … 44`, whose search at the leaf index
`7` stops after 79 attempts (the fewest over the leaf indices `0..=1023`). Both `Spec.lean` and
`xmss.py` support pruned keys over any leaf range (`keygen`), whose `P` and randomizer's secret
bind the range and whose tree holds surrogate nodes outside it; the verifier takes them as any other
key. The vectors: signatures of pruned keys over the leaf indices `0..=1023` and
`2^32 - 3..=2^32 - 1`, signatures that only the sum check or only the root comparison rejects, parts
of full key generation, and `keygen`/`path`/`sign` checks.

`#guard` evaluates the interpreted code of the scheme: one Keccak-f[1600] call costs about 1.6 ms,
and the one evaluation of `sign` (`2^10` one-time keys rebuilt and 79 attempts, about 243,000
calls) takes nearly all of the module's time.
-/

namespace Tests.Spec

open leanXMSS leanXMSS.Spec leanXMSS.Model OracleComp OracleSpec

/-- The model's oracles answered by Keccak-f[1600] (no coin and no inverse call is made). -/
def keccakF : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- A computation of the scheme, run over Keccak-f[1600]. -/
def run {α : Type} (x : Perm α) : α := Id.run (simulateQ keccakF x)

/-- The seed `S`, from which every secret derives. -/
def seed : Bytes := (ramp 32).map (· + 0x80)

def message : Bytes := (ramp 36).map (· + 0x21)

/-- The SHAKE256 call of a key over the leaf indices `first..=last`: its `P ‖ SK.prf`. The full key
is the one over every leaf index, `0..=2^32 - 1`. -/
def keys (first last : ℕ) : Perm Bytes :=
  shake256 (TAG ++ List.replicate 2 0 ++ be 4 first ++ be 4 last ++ adrs KEYS ++ seed) (N + 32)

/-- The verifier's steps without the length and sum checks: the digits' sum and the root reached. -/
def rootOfAnySum (pk : Bytes) (e : ℕ) (m sig : Bytes) : Perm (ℕ × Bytes) := do
  let P := pk.drop N
  let x ← digits P (pk.take N) e m (sig.take N)
  let values := chunks ((sig.drop N).take (V * N)) N
  let ends ← values.zipIdx.mapM fun (value, i) ↦ chain P e i value (x.getD i 0) (W - 1)
  let leaf ← th P (adrs WOTS_PK e) ends.flatten
  let top ← climb (treeNode P) leaf e (chunks (sig.drop (N + V * N)) N)
  pure (x.sum, top)

/-! ### A signature of the pruned key over the leaf indices `0..=1023`, at `7` -/

def lowPublicKey : Bytes := hex "980b8a71ce586bf5ef300d4c6d378e6eadc58fe4f8e3a1567ec3f1f6ac1e407f24bb1221"

def lowSignature : Bytes := hex (
    "ce8844dae35a55d508b67f2f667aff3157919a98f21f332254e3aa4b4f352270cb3a4fc1900b24ab6c8e955e" ++
    "f2ee9aeecbf3a10baf7b0d8a78e7fa28b05ce949d1c845568f16b756f327c404e514d03a09cf4de9bd7284921a13ba43" ++
    "39dcf3b2acce6f17c27bbb102a2fb3b8ec707ba076572f99a085b8a1d61a17cbcb1fe1b43f7331ccec39c4c215c79bad" ++
    "23182d0154d49b882ba74c92aed8f9185e8612b20da7ec936a4db227a80f6afa2d268fdcb129e0582089081e92c1e724" ++
    "befb8fb9dc03667984e617bb0ca666fa33a90f0213a10905326fdd204709f070eeb730e031ea5f0d4041cd818ad18426" ++
    "071e5bfb38252cb939a9240ea7b33158eeb77ba5466a946e4ac6f558238a23a3101ac21050f5e1894965704a5325fe17" ++
    "2ef71d1a316c69ba87a4fe8cb48974594313f95e201ea162db862e16a72e0c2c75394558c521d22309ca9ce2dbd1f067" ++
    "4a2d7e10bf36847615606fd761f7c425ec5f063f6c3938aeeda822beba1ade22e4eb838e2889148811c3c6dee0ff2420" ++
    "34329ae5cf83fcbfd65625a3588fc2dfbfc53a8aae911630c8a1e2bd0edbfa12ee3288cb57d18804b15587b0b3ebce81" ++
    "3be74037796252f18f0ad4c46cafbb093bac97adcddbf7587ad24ffc69c7a94e1d4e359426c95af3f337fdd9e9dc1b7e" ++
    "2a3dc16ef424194b6adf3e6b9586831bc12c069994ddd19496e0a8027668de3ed6bf29fa46adb12f5a317302694cfbc9" ++
    "c4f299de507b0e6fdbca5e978b30dcccae567688a1842f1cb87df8a9d591de4152d9c0d2a32726a5afa0c532cf725a0a" ++
    "2dc2b04902b06331e4efcfb5c0e855510e8dd63ea57119d086339d53e47f328303c8f1c6313af40c66a1200e04da846c" ++
    "c05c2528b8f2d1f57bd3d50a529a2c6670a2cd9f18ede144fe32faccbc095188be3d5890bf199354c34f25f069dbdae1" ++
    "acdfbb1e3a4eeb72820544dc4d02ffc875ac9e02db97c1901280cab9028c4c7a755109487aea73b6f946d9a1ff1591b6" ++
    "e775ba0eb19580384915e0bb45a22b565d6a82c7e73cac2076be35585adc28cb5770c0f02fa53dbb2411767609b61493" ++
    "3ca3c993e8ec4202ccff193357721f08388af2fcb3b9d65ad11ca88938e91ddd5d16d5620d34623f473b092d7b59d078" ++
    "233d3850d6ef9ea405bc85ac55432800560ef24f0157ea43b62d9dd5e2d4c874f4f813a59a69d96efe8b1605ea359b2a" ++
    "e94f4dd77c780498e0c50a04bbe2f19854c803d3145d941fdef55d58f6b0ff0b03d927e872c3cbac1e84699f4feba6ae" ++
    "a8e4db5bd83b872b7a6cec43cc42d03d9a0970e7cc4f79b6296fc27c74054eb1647115df95fee5b761ef67068126daf1" ++
    "5b0d2fefe32153a1ebb413cee1a0d58402e2d76d73cede382034ff5701993b6114dc6d71dec315bcf09663f17098f644" ++
    "111cc9946fd3802f301a8a3a0575ce26a7451bd0a81636747e7d20ff9d13f250650084b8480b4628c745e1da4fe92fa5" ++
    "db51d366f4244fc03d51e0ada9872d0fd4068b385cba7b98bdddbae08182ddaf44241f26c484e790c6482d0245d2fe83" ++
    "0d773d1cdbdca46242c918169c60f8ffbb045d70acfb4872d5e4955fa2e4d81ad71b5e6c49418e64e53ed803096b5a4c" ++
    "a2548a286177bf699a0ce1af9dc242809b0dd44fa8bfa54dffb4541bce3aa3c9bc7449dc1f9376d0ce328ba7bb4ff0a5" ++
    "36a2ee38eae7761f0436159d38788ab40d26a79ad556da3f2cf31a5fdce18ded3571713353afbf5d4e9edd9067d9a8e4" ++
    "5569514f6047f56fc36ee2a795bfda9eebd7d28509d3ab15846efa15ea3bc1d6289b9efe7cbacddcddac4b1b7f351e00" ++
    "97cd695a56bff9b3578c560fd1299a0fa2392d4ff35fc2c10588e7268f39501b9051ef8873c811ea7188e9cf1b27d29a" ++
    "59ae646d38ae296955b33707c1081455f29cef10de2588a69388b652b93211143156ed553485e42bad5a806c2474c8ee" ++
    "c933ccc5f946b26f32a5f09b7917a8636450f13a7e028c4026ecb562b70f1b4b9b7b62c743c57aef48b1529ff4d14810" ++
    "37d6f02ce284fb9ad8a7e702fc96c6b635a205e90feb9d6d7e25dfde1ed7a12e80db142326801e8a3d852a1e6179efda" ++
    "cead3846a05144b09083e6eafe85a5f1ea582b4fdce2761fdbbfe26caaf3692ba15ea546ff9a5b9ffad9d8640731b5f7" ++
    "91b7890e8972d09096d367ae5e57673a8803b9ea7ed84726084f1a6ac3e65c41bee38a703506a6a87e97ff624ca1ae6f" ++
    "f5d82f9eb505a97550d5c2c5a22b58bf04667eb45d352c58a0d3e63f6e7d87764bd8378093086913edfb9c17cbdb5b38" ++
    "a5a185707bd931bfe3dd8d7e38d72d496764c81931fbc2525a7146d16d862b5bdd5509a8f2dbbe8609639898b37e1276" ++
    "571f24f6e9b3ebcc7b63b58ce470ecc0ac797c76dd13e34ffebe64c71035d3b208148aea2982a57b01e4bcddcea8e392" ++
    "eee90bd35c37f3df14170e7af344fa5e1d85f92c66c50ec840fcf6767097151eb4ced9fddf8f5410f4b929a4130b7eb9" ++
    "ec157f8b54ce8f430f370e1b816d96b8cb036e6e824f473d8d76f1e25cb17261d56987962c5d8a624f322ab626d45787" ++
    "3dd09701b618c70a604ec8609aadeabc4bc067cdbcd645f1c118f678c01b56a6a8f467a5a7c7ec6cc3d63d8a89322615" ++
    "50f396b158f573994dda61e19b95c01e9e43e4bdd3f4")

def lowP : Bytes := lowPublicKey.drop N

/-- The pruned key's randomizer's secret. -/
def lowPrf : Bytes := hex "f0ad07c603483f543b1e3b6c5f7fb7e943edace45535ce7241bdd23b130fcaa2"

#guard SIG = 1890 ∧ lowSignature.length = SIG ∧ lowPublicKey.length = 2 * N

-- The pruned key's `P ‖ SK.prf` binds its range `0..=1023`.
#guard run (keys 0 1023) = lowP ++ lowPrf

#guard run (verify lowPublicKey 7 message lowSignature)

-- Rejected: another message; one bit flipped in the randomizer, in a chain value, in the path.
#guard !run (verify lowPublicKey 7 message.reverse lowSignature)

#guard !run (verify lowPublicKey 7 message (lowSignature.modify 0 (· ^^^ 1)))

#guard !run (verify lowPublicKey 7 message (lowSignature.modify 96 (· ^^^ 0x80)))

#guard !run (verify lowPublicKey 7 message (lowSignature.modify (SIG - 1) (· ^^^ 1)))

-- Rejected: another leaf index (`6`, `7 + 2^31`, `2^32`, `2^32 + 7`).
#guard !run (verify lowPublicKey 6 message lowSignature)

#guard !run (verify lowPublicKey (7 + 2 ^ 31) message lowSignature)

#guard !run (verify lowPublicKey (2 ^ H) message lowSignature)

#guard !run (verify lowPublicKey (2 ^ H + 7) message lowSignature)

-- Rejected: one bit flipped in the key's root, in its parameter.
#guard !run (verify (lowPublicKey.modify 0 (· ^^^ 1)) 7 message lowSignature)

#guard !run (verify (lowPublicKey.modify N (· ^^^ 1)) 7 message lowSignature)

-- Rejected: a signature, a key or a message one byte short or long.
#guard !run (verify lowPublicKey 7 message lowSignature.dropLast)

#guard !run (verify lowPublicKey 7 message (lowSignature ++ [0]))

#guard !run (verify lowPublicKey.dropLast 7 message lowSignature)

#guard !run (verify (lowPublicKey ++ [0]) 7 message lowSignature)

#guard !run (verify lowPublicKey 7 message.dropLast lowSignature)

#guard !run (verify lowPublicKey 7 (message ++ [0]) lowSignature)

/-! ### A signature of the pruned key over the last three leaf indices, at `2^32 - 1` -/

def highPublicKey : Bytes := hex "ae6d631a3f3f85c5b1776907ce0432bb6ffb6352ed2b50832dd0764e71c4011a62a61a78"

def highSignature : Bytes := hex (
    "edec59e0381c9518462aad2ed33ae2331bf0b83827cac4dacc0d00db35fa6da77cc7333108b0017189850ce8" ++
    "3e555155a16686b6edb7d8eb42b506af783b0a447fd09fb1c68e4c64d02c1e2de21e76dc6403068fc03cca332ac30e0f" ++
    "8a6eed67eb979d895438cb74be7f3d52c82748551aea0719b819605bc08fb092d81f36f7be3d52c3143bb4d224a17f67" ++
    "66196b5eb4dedb5300d1b7b13d68403d772d4d9eadcd6ee9ea66991c2cdaa36405fcc7c7ae9c7f909ca3de8b4b137f51" ++
    "5955f3e50bfd7957413d2200ad1165414858b585c7eaa622c8244d0c9166d00bda5d508bb75aa53bf3c2ec6237681c58" ++
    "a928920f6a139f2a00461ca68148cd102ce8d6c02070884021c35959634ca46594227d8f6b61c1e5e2d41542597a8164" ++
    "b030d4b1631bfc062111554c98fb8efb83dbfcb25c0766fd5d918f2ce18f11ff6c9cbf258cd9ff6bc016fdad3141fff0" ++
    "a7fd5fc13fa0ca49bbbe89b380f4a3b4726bca3fd5005ebc2c3fb9fa24537b008304744ef6ceed37807b2e2ae8b4806b" ++
    "f56cca59481f30457dfd4518aca9fe6cc5bb6c90de3962a903d5f8e1f08e34cad7c3228582ecd3fc883ab189d316b182" ++
    "6efd155eadfd37d4ccc5010901897edb013d33e9fb745701861d77173280248824effe2da49af4e3e3c49f038b34a2f0" ++
    "de9d912ae8307bda984550e26ca0a4a6415f660a4e3eafaf56053078fe8fff72903fcb6b33f60541ccb65279dca82ba2" ++
    "efe187d9228490ab2a10d0113beca21a57bf05d4b91b09fe52fa6c509c2a50da29b52b798359f3785e55654aa8ff57c7" ++
    "52c37fd08daea855d5bcf155f59a72a0c71d9f67fb7b2843b04117322800dd4aee6083a2e0935a38437100619a6be99f" ++
    "674a5672536902444c79c8c9a88bbbd950aa30d80a90103c296382c61ac1b2edc304ed5c3d8e71b47896c8ed0b73e64b" ++
    "92720414ddc6ee062a1dbc56d732c1ab976fa9962a7ecb481f800bf17ae94df14a04e415b6d98b1198e5f2e96bba3399" ++
    "97734c98741a72c2890cc48b105e47df5f83965bcaf03970ccc91e4d891e3b5e38657f3e485b299149c2d4542fd89fd5" ++
    "b4c94d5c19c1652663cc36f39070b73833b8b4ca775481f8c94999a98440948d7ff7d7ad58ff0e0264933b3e7883912c" ++
    "e51f7b5d469fe249cdb79cf29e535eb3b667798b5ffe4641c6a3e415bd2e477da845a72a79798a4bc3fd3d6e36ced953" ++
    "a339780ffdfb23d7ef32ac096a69d26e01a994963bf74796f9fe299b7e65cd62f181cda6eecee577b4d312954e27f433" ++
    "7a98690ca172a1ca08c752a9e3434efce3e0061db9087c316ba7c5aea6871db481ce9b09f4554d64d0443a6a5a5357dd" ++
    "e15768f9f69e65b4cf2e5079669a90e04ba3df28ca893e1397d5d4c67f73b91ae5489fd59bb367612f21eae648674b43" ++
    "ffc3b13d2d17ece3cec0e42ed77cf46b9629ff93770f990e172b42faab248f81b7c7a858e94b93d359b0cfc11902de69" ++
    "ab364af880929f2f4692eae84ba3cf89b322623cdbd4ff25d42911773fd4be21659c2435cb335fc2ffbbcc3208edaaf7" ++
    "9e5f73c1bff05e3090b3e8065ce32e353a1d3681e12a028f948cebe7571972ecce86674c211bd873eb0a3ba6e13bfd7f" ++
    "716cc7e0af09604dc99842297173cdf18b2cedf5b163cf3f3d7487af0b238eae3f81daf6a4e940c0cc9af6e881245c8a" ++
    "20ad4aa8725542b5e09df5dba0df9f3a1722982ce188e89284e8c34bcddf58ee18bb4644a188e31121ad2ad5b77755d5" ++
    "fde5a0ab850ddd7315b652994c9bc9035e21f2eac1acc3df67fdc75d03d751c3242c10effefb89577562f45f476a3d21" ++
    "750fd34f237b951b87af7b639970ab980869e6d21e2b293bf9865d2c06d9ad0504b56f22ca1ad159ebabfe32cce5fce5" ++
    "c9aacfa8a21546306d75b747fd1d55de6fb44d128416cbeab10081b9e732f4d229413739f840cd8633aa138c99ce6ce6" ++
    "bc73bc695401416236fb4b027c13ec3de7219fbeb60af908b386d5c593f06e981ae03d6fe6e532d39c96cc41b4ad79ca" ++
    "d5e372345e644cd15bea7b11383400e2259840328ed5561beb12aa152d4e33440c6ef6e806ef1f05c99fcf834c2d2e89" ++
    "b4f74cb446703892ad479457d35fb89204fbce39a87b0b018be6b9f24b3e8be589b690bef8f2dd137ae6016974d1594b" ++
    "bc8e256a4b48e1db8c7832d0177add5719aee16bc0bfdc5800ce864909cc720a69e508d7c8e082a8aab9c79977de8940" ++
    "64249425c68919997ef48a7940c6dd340ecebb412d22247789e1a0582554182ae68568fcdd61650f2f6ed88b3738d0d7" ++
    "c0273582e2f295d79df1eaf6ecf561a0d2f62bf66504f2fc1103f910c9a652a0829cb74fb061c007510ab5ccd043f751" ++
    "0bacf924ba699e9d2552cf2b62342014aed84fed8b59a1e99953ac805d6165bfeac84276122feb3c50198eaae476e35c" ++
    "f19b15776df81cabafeb34bb95c107a0a1fa49bd10544b2312251ad80d5590d2d3f926bb5bd403f3042e2db7d2777983" ++
    "8322547f9bccafc3d4ceb81792585d39a789f254a2372cd6bf3283cd1581ac26b896b336bc4c366fe8b3dd9e80267e6f" ++
    "c22f6c01186c721e491d137c1ddf659d1ee0315383f83484f8998456df5f4412e4329d4450c42c7c772ee97b0ef0c745" ++
    "04c6df0304f9a1f3b6ecc2681efa996e2055db955dd5")

def highP : Bytes := highPublicKey.drop N

#guard highSignature.length = SIG

#guard run (keys (2 ^ H - 3) (2 ^ H - 1)) = highP ++ hex "a1500fbe99cbbca594d674099454507164c76392545a5519a10d1e5bec868d17"

#guard run (verify highPublicKey (2 ^ H - 1) message highSignature)

#guard !run (verify highPublicKey 7 message lowSignature) ∧
  !run (verify lowPublicKey (2 ^ H - 1) message highSignature)

/-! ### Digit sums `T - 1` and `T + 1`: only the sum check rejects -/

/-- `highSignature` with the randomizer replaced by the first from zero whose digits sum to `146`,
95440, and the chains opened at those digits. -/
def sum146Signature : Bytes := hex (
    "0000000000000000000000000000000174d05555510b28f60e6a9bd87f64d51c2c382cc85aa71d0ab41c0366" ++
    "e9f5d2c1f0e08a9b0868d8eb42b506af783b0a447fd09fb1c68e4c64fd30aceae84ccd46492356e652f7633416c00e0f" ++
    "8a6eed67eb979d895438cb74be7f3d527bc79ed6862a5a364fa7f9b4e597fc257bc726d8193dd8fde5ab832b7f398159" ++
    "60912e2f80fb794f827408a47bf2dbeb1dc5b7774a37f6e033dd6cd1e2b944921e0ba97ef77420ab4ab492e03c59e90a" ++
    "8c46dd9e26fb8754032a70e5f8cdc066a1352274174f5c4bc8c3f91f83a6edaa5459258d87e78b4c27f99a270e302ab5" ++
    "61c73641097087ceab596154c7e556682ce8d6c02070884021c35959634ca46594227d8f6b61c1e5e2d41542597a8164" ++
    "b030d4b12cf7c04e6adc7b5739796a14be634c2a9e251787c0f07474fe7b0e8a7aba8fbc54cc12f1c016fdad3141fff0" ++
    "a7fd5fc13fa0ca49bbbe89b380f4a3b4726bca3fd5005ebc2c3fb9fa24537b008304744ef6ceed37807b2e2ae8b4052b" ++
    "ae859f375164a96987f0d7ef463e140b8a21c66b2ace6660975bdc67d92086bbc9baa9e11136899508a876c305efba84" ++
    "1b8f0775daff03c2ef4ac80ccabddbc70d5ef3f92ca75701861d77173280248824effe2da49af4e3833684cd624c079f" ++
    "5f217bb93437c96982c350e26ca0a4a6415f660a4e3eafaf560530783ce94656c7e783c188d0be3df4048320fa39ec20" ++
    "54acca1e3a8f8fbd1bfd6f58a3f1fcf73e58b061116502ba7287cec1889d895dbea6fe7ca32c00fd10e6873eed0a2423" ++
    "7325e312d25221f0399b44f238dcc558c8bb76271eb33ed5e6f06c808b3fe4cffc2aea60ea523a7445ecd386d85c9b36" ++
    "84a774834459ae30e1589a0de9fb25f4a460c4fbba701a4b546d12eb37f6b11ff85e09b2453047b992fc9aa18e0fe64b" ++
    "92720414ddc6ee062a1dbc56d732c1ab976fa9962a7ecb481f800bf17ae94df14a044fa07ab9c43eb3e1f8abe66ea60a" ++
    "c3ca9c4314d2f42f56111d7131d88c1e5a95cc909f283970ccc91e4d891e3b5e38657f3e485b2991db1f3650cfbe8a60" ++
    "28f6f8c6daf72f3116801e8e46982ea72771b36a243c44c254dae8050eae5ab04a4bb37a5d3f986e0a8bafcf2cbd79f5" ++
    "2afbf4d677bcca89239888e9e6f2aca652958b4808b8736bb446cc17fe1293be9e71e186510ad15d2c70a723aad6b095" ++
    "f005abdc85650a0b5853e013f52b44936f505eabac7e099cb9f1d107310ae46da3fedd72f7812ff9a40a1b1b203bf775" ++
    "2d80419d1ec142ee883783c256deb84581caf5b352efe11750209178a6871db481ce9b09f4554d64d0443a6a5a534100" ++
    "20d2fa12dcccaccdced06a7c9affed894ba3df28ca893e1397d5d4c67f73b91ae5489fd59bb367612f21eae648674b43" ++
    "ffc3b13dcc9a3647885cadad967331993c3e565e2a8daa8018625d6e22d77e3472d59bf37297d74e89e09c734a5ba6cf" ++
    "b4c90f0e331deb4a19399c15544ce23b52381d6854e3fad1146d8c249616c697814f39aa9d6822ab601364b170549186" ++
    "dd174e48120282e3200c59af971b23dc3a1d3681e12a028f948cebe7571972ecce863516769007b21f84a5a1ea914e87" ++
    "9daa671df5be6fbe599b5ba070584e1171a09c3f4432cf3f3d7487af0b238eae3f81daf6a4e940c0d7debe46a0cda3c2" ++
    "34ba431175440583c15b42034f8e949d6d237e474bc86fae1e06703bd7cac4af3a0744387ddcf8bf371cce7c3d5cfa1b" ++
    "689ad2ba203176c0d8b94223c9d4b1f4fe2838ec0b344ba75e098bee0fe0e0b533948c3198e28246adb09f5eff0acf4b" ++
    "9f0b5baf237b951b87af7b639970ab980869e6d21e2b293bf9865d2c06d9ad0504b56f22ca1ad159ebabfe32cce5fce5" ++
    "c9aacfa8a21546306d75b747fd1d55de6fb44d128416cbeab10081b9e732f4d229413739f840cd8633aa138c99ce6ce6" ++
    "bc73bc695401416236fb4b027c13ec3de7219fbeb60af908b386d5c593f06e981ae03d6fe6e532d39c96cc41b4ad79ca" ++
    "d5e372345e644cd15bea7b11383400e2259840328ed5561beb12aa152d4e33440c6ef6e806ef1f05c99fcf834c2d2e89" ++
    "b4f74cb446703892ad479457d35fb89204fbce39a87b0b018be6b9f24b3e8be589b690bef8f2dd137ae6016974d1594b" ++
    "bc8e256a4b48e1db8c7832d0177add5719aee16bc0bfdc5800ce864909cc720a69e508d7c8e082a8aab9c79977de8940" ++
    "64249425c68919997ef48a7940c6dd340ecebb412d22247789e1a0582554182ae68568fcdd61650f2f6ed88b3738d0d7" ++
    "c0273582e2f295d79df1eaf6ecf561a0d2f62bf66504f2fc1103f910c9a652a0829cb74fb061c007510ab5ccd043f751" ++
    "0bacf924ba699e9d2552cf2b62342014aed84fed8b59a1e99953ac805d6165bfeac84276122feb3c50198eaae476e35c" ++
    "f19b15776df81cabafeb34bb95c107a0a1fa49bd10544b2312251ad80d5590d2d3f926bb5bd403f3042e2db7d2777983" ++
    "8322547f9bccafc3d4ceb81792585d39a789f254a2372cd6bf3283cd1581ac26b896b336bc4c366fe8b3dd9e80267e6f" ++
    "c22f6c01186c721e491d137c1ddf659d1ee0315383f83484f8998456df5f4412e4329d4450c42c7c772ee97b0ef0c745" ++
    "04c6df0304f9a1f3b6ecc2681efa996e2055db955dd5")

/-- The same at digit sum `148`: the randomizer 122184. -/
def sum148Signature : Bytes := hex (
    "00000000000000000000000000000001dd485555510b28f60e6a9bd87f64d51c2c382cc8db7a8a63c7a76ecc" ++
    "0d79933b7ee0978fc5b3147ddad69b78dbecc9bf24d0fb3d9f8de6ec429ea9215f5dbbbd30085ac8e2d1633cdb530e0f" ++
    "8a6eed67eb979d895438cb74be7f3d5267d179d0edb5bbcb37a439b4863d6a37f85436f7be3d52c3143bb4d224a17f67" ++
    "66196b5e80fb794f827408a47bf2dbeb1dc5b7774a37cf4f962518460a9bbe6c64a66e36c391a66c896ff9499018a034" ++
    "7a21cb43483aef67da092200ad1165414858b585c7eaa622c8244d0c9166d00bda5d508bb75aa53bf3c2ec6237682ab5" ++
    "61c73641097087ceab596154c7e556682ce8d6c02070884021c35959634ca46594224648baead665995813e87eb94c19" ++
    "24b7d7d22cf7c04e6adc7b5739796a14be634c2a9e2548bd701a3f35ce6980ed42ef93aaa4088b7286eeeaf2e47d282b" ++
    "267657cbf93cb0e7f545721c01b99313a918d339472d7a26866130a5095398d5e4a8b57e3769f31b06b15ee60de0052b" ++
    "ae859f375164a96987f0d7ef463e140bb71dccbda82a3371b79a8824333b271dad61a9e11136899508a876c305efba84" ++
    "1b8f0775daff03c2ef4ac80ccabddbc70d5ef3f92ca7cb390b7927c04a5955b347a5660652bff5efe3c49f038b34a2f0" ++
    "de9d912ae8307bda984550e26ca0a4a6415f660a4e3eafaf56053078aadca642b77ce2dc06ff7356b2b9908aa671d575" ++
    "0161901d1449e2d81e33abde45fb104e45797d9f7fdc003355ee9682b2e9d54a00f52a2eda93e7c572094179dbcbb3fe" ++
    "df0ea7359a64c6c768d6fb4e996b81bc6d0e927b074b94f5b71687e1ab2943775ed13b0dc5db8f8045ecd386d85c9b36" ++
    "84a774834459ae30e1589a0de9fb25f4a460c4fbba701a4b546d12eb1ac1b2edc304ed5c3d8e71b47896c8ed0b73e64b" ++
    "92720414ddc6ee062a1dbc56d732c1ab7183c137d5c7c28c4b8b3069f807faf7fd7af9b0532d2396fdb78d32bd210d71" ++
    "70dbabc67cf9fded201f69dd0a8eb32bb888708a70a93970ccc91e4d891e3b5e38657f3e485b2991db1f3650cfbe8a60" ++
    "28f6f8c6daf72f311680c15d8d4c69dab28f06de512269e1c741868d8440948d7ff7d7ad58ff0e0264933b3e788342a2" ++
    "fde4d55c18c26b0150f947a119cc337852958b4808b8736bb446cc17fe1293be9e71a72a79798a4bc3fd3d6e36ced953" ++
    "a339780fb8984ed989567ca50803f1c277a26db3734f3d1edd1d8543ec694b3b9b40fa7ce2f11df2701d50a0eb11e585" ++
    "f5936e677a74a1d490fd52a9e3434efce3e0061db9087c316ba7c5ae2d61dd5723da074ca1bcde75c2f78f932c204100" ++
    "20d2fa12dcccaccdced06a7c9affed894ba3df28ca893e1397d5d4c67f73b91ae5489fd59bb367612f21eae648674b43" ++
    "ffc3b13d684692ca2a6889d50bb5c009c6237dea22059d8d26a41ae6896ce8c01a8f3fc7f52d6a8289e09c734a5ba6cf" ++
    "b4c90f0e331deb4a1939497061b283d602813ecc55949f7f02b2b3dcf2941ef5324be18ea9f53c1e78810a3b40da9186" ++
    "dd174e48120282e3200c59af971b23dc31ae526cab9ba1e27c453efe58c20b4514bb674c211bd873eb0a3ba6e13bfd7f" ++
    "716cc7e0af09604dc99842297173cdf18b2cedf5b163dec50d0bf48180ff5d9784f6b8544635d6bed7debe46a0cda3c2" ++
    "34ba431175440583c15b42034f8e949d6d237e474bc86fae1e06703bd7cac4af3a0744387ddcf8bf371cce7c3d5cfa1b" ++
    "689ad2ba203176c0d8b94223c9d4b1f45e21f2eac1acc3df67fdc75d03d751c3242c8c3198e28246adb09f5eff0acf4b" ++
    "9f0b5bafdd6f57bd7cc365a8c21dc19a61a0eac9d44a293bf9865d2c06d9ad0504b56f22ca1ad159ebabfe32cce5fce5" ++
    "c9aacfa8a21546306d75b747fd1d55de6fb44d128416cbeab10081b9e732f4d229413739f840cd8633aa138c99ce6ce6" ++
    "bc73bc695401416236fb4b027c13ec3de7219fbeb60af908b386d5c593f06e981ae03d6fe6e532d39c96cc41b4ad79ca" ++
    "d5e372345e644cd15bea7b11383400e2259840328ed5561beb12aa152d4e33440c6ef6e806ef1f05c99fcf834c2d2e89" ++
    "b4f74cb446703892ad479457d35fb89204fbce39a87b0b018be6b9f24b3e8be589b690bef8f2dd137ae6016974d1594b" ++
    "bc8e256a4b48e1db8c7832d0177add5719aee16bc0bfdc5800ce864909cc720a69e508d7c8e082a8aab9c79977de8940" ++
    "64249425c68919997ef48a7940c6dd340ecebb412d22247789e1a0582554182ae68568fcdd61650f2f6ed88b3738d0d7" ++
    "c0273582e2f295d79df1eaf6ecf561a0d2f62bf66504f2fc1103f910c9a652a0829cb74fb061c007510ab5ccd043f751" ++
    "0bacf924ba699e9d2552cf2b62342014aed84fed8b59a1e99953ac805d6165bfeac84276122feb3c50198eaae476e35c" ++
    "f19b15776df81cabafeb34bb95c107a0a1fa49bd10544b2312251ad80d5590d2d3f926bb5bd403f3042e2db7d2777983" ++
    "8322547f9bccafc3d4ceb81792585d39a789f254a2372cd6bf3283cd1581ac26b896b336bc4c366fe8b3dd9e80267e6f" ++
    "c22f6c01186c721e491d137c1ddf659d1ee0315383f83484f8998456df5f4412e4329d4450c42c7c772ee97b0ef0c745" ++
    "04c6df0304f9a1f3b6ecc2681efa996e2055db955dd5")

/-- The chain values of the one-time key at `2^32 - 1` of the high key opened at the digits of
`message` under the root `root` and the randomizer `R`. -/
def opened (root R : Bytes) : Perm Bytes := do
  let e := 2 ^ H - 1
  let x ← digits highP root e message R
  let starts ← wotsSecrets highP seed e
  let values ← starts.zipIdx.mapM fun (start, i) ↦ chain highP e i start 0 (x.getD i 0)
  pure values.flatten

#guard sum146Signature.take N = be N 95440 ∧ sum148Signature.take N = be N 122184

#guard [sum146Signature, sum148Signature].all fun sig ↦
  sig.length = SIG ∧
    sig.drop (N + V * N) = highSignature.drop (N + V * N) ∧
    run (opened (highPublicKey.take N) (sig.take N)) = (sig.drop N).take (V * N)

-- The verifier rejects them, and the root they reach is the key's.
#guard !run (verify highPublicKey (2 ^ H - 1) message sum146Signature)

#guard run (rootOfAnySum highPublicKey (2 ^ H - 1) message sum146Signature) = (T - 1, highPublicKey.take N)

#guard !run (verify highPublicKey (2 ^ H - 1) message sum148Signature)

#guard run (rootOfAnySum highPublicKey (2 ^ H - 1) message sum148Signature) = (T + 1, highPublicKey.take N)

/-! ### A root one bit away: only the root comparison rejects -/

/-- `highPublicKey` with the last bit of its root flipped. -/
def rootBitPublicKey : Bytes := hex "ae6d631a3f3f85c5b1776907ce0432bb6ffa6352ed2b50832dd0764e71c4011a62a61a78"

/-- `highSignature` with the randomizer replaced by the first from zero whose digits under the root
of `rootBitPublicKey` sum to `T`, 77612, and the chains opened at those digits. -/
def rootBitSignature : Bytes := hex (
    "000000000000000000000000000000012f2c185dd6eca9ed91343a8794514131552e0b13d9ea9ee593b9fbef" ++
    "f69ee722e06159a61a37d8eb42b506af783b0a447fd09fb1c68e4c64429ea9215f5dbbbd30085ac8e2d1633cdb535c2b" ++
    "dacc491a4cb22f69c131739e9ebb80b77bc79ed6862a5a364fa7f9b4e597fc257bc736f7be3d52c3143bb4d224a17f67" ++
    "66196b5ee115f0884c19c641553c562653fafe99c115cf4f962518460a9bbe6c64a66e36c391a66c63a6db6f1b49719c" ++
    "0dc08775df5a8789954870e5f8cdc066a1352274174f5c4bc8c3f91fd30a08de8e033a98514660f317e8bc0d5f892ab5" ++
    "61c73641097087ceab596154c7e55668f28c3e4d315cae7744dfd9d7c7a6313b1d707d8f6b61c1e5e2d41542597a8164" ++
    "b030d4b1631bfc062111554c98fb8efb83dbfcb25c0766fd5d918f2ce18f11ff6c9cbf258cd9ff6b5448c411a63dc412" ++
    "35e440c3ccf13d1a2942721c01b99313a918d339472d7a26866130a58a9663a6b49d1f77bb27167ef48e54cf12d87fdd" ++
    "4aa188987fcf979bda2f9acb17afdf53b71dccbda82a3371b79a8824333b271dad61a9e11136899508a876c305efba84" ++
    "1b8f0775daff03c2ef4ac80ccabddbc70d5ef3f92ca70f9ffc382dbafd55d7ce19109a32fa1dd2ff833684cd624c079f" ++
    "5f217bb93437c96982c362074bf175110d571b3b3789c6c7ae0a84173ce94656c7e783c188d0be3df4048320fa39ec20" ++
    "54acca1e3a8f8fbd1bfd6f58a3f1fcf745797d9f7fdc003355ee9682b2e9d54a00f59a1c2357ddcbc8d2a21542d0e4fc" ++
    "9004e3028daea855d5bcf155f59a72a0c71d9f67fb7b7007bfda685a415655730624fa628ede6f9745ecd386d85c9b36" ++
    "84a774834459ae30e1583f3316dace78ad5df1d012dee2b80626d21f1ac1b2edc304ed5c3d8e71b47896c8ed0b73c1fc" ++
    "90464b0261fe20c2b6454b9c591b51f3976fa9962a7ecb481f800bf17ae94df14a04f9b0532d2396fdb78d32bd210d71" ++
    "70dbabc67cf9fded201f69dd0a8eb32bb888708a70a9b1725a3e957e6f40643473a5e501edd9965edb1f3650cfbe8a60" ++
    "28f6f8c6daf72f31168068981954fd1b04f90c8fdf068c21d27b1a378440948d7ff7d7ad58ff0e0264933b3e788379f5" ++
    "2afbf4d677bcca89239888e9e6f2aca6e1908d22c37c45435c12e515f9100a6d5581c533bd3cc564747e1e4e42745922" ++
    "f543f832b8984ed989567ca50803f1c277a26db3734f32badf6cc53ca0d7623e3bde46d9ee002677701d50a0eb11e585" ++
    "f5936e677a74a1d490fd52a9e3434efce3e0061db9087c316ba7c5aea6871db481ce9b09f4554d64d0443a6a5a534100" ++
    "20d2fa12dcccaccdced06a7c9affed894ba3df28ca893e1397d5d4c67f73b91ae54882e58b419e6b0adfb6656e0d8a83" ++
    "a3ed1c46684692ca2a6889d50bb5c009c6237dea22059d8d26a41ae6896ce8c01a8f3fc7f52d6a8259b0cfc11902de69" ++
    "ab364af880929f2f4692eae84ba3cf89b322623cdbd4ff25d42911773fd4be21659c2435cb335fc2ffbbcc3208ed9186" ++
    "dd174e48120282e3200c59af971b23dc4ee776b70ebf3cd4e5b4e4f96580819cdeec3516769007b21f84a5a1ea914e87" ++
    "9daa671d254b2d33c567656b1bffccd1d989c0acbb81cf3f3d7487af0b238eae3f81daf6a4e940c0d7debe46a0cda3c2" ++
    "34ba431175440583c15b62b414d1781354b5d98ed87f08c5b29cf68bcddf58ee18bb4644a188e31121ad2ad5b7778cb3" ++
    "670fe41058a97c26047692e93c3222015e21f2eac1acc3df67fdc75d03d751c3242c8c3198e28246adb09f5eff0acf4b" ++
    "9f0b5bafceca751abb56a69021a3f7b087324ec3134e293bf9865d2c06d9ad0504b56f22ca1ad159ebabfe32cce5fce5" ++
    "c9aacfa8a21546306d75b747fd1d55de6fb44d128416cbeab10081b9e732f4d229413739f840cd8633aa138c99ce6ce6" ++
    "bc73bc695401416236fb4b027c13ec3de7219fbeb60af908b386d5c593f06e981ae03d6fe6e532d39c96cc41b4ad79ca" ++
    "d5e372345e644cd15bea7b11383400e2259840328ed5561beb12aa152d4e33440c6ef6e806ef1f05c99fcf834c2d2e89" ++
    "b4f74cb446703892ad479457d35fb89204fbce39a87b0b018be6b9f24b3e8be589b690bef8f2dd137ae6016974d1594b" ++
    "bc8e256a4b48e1db8c7832d0177add5719aee16bc0bfdc5800ce864909cc720a69e508d7c8e082a8aab9c79977de8940" ++
    "64249425c68919997ef48a7940c6dd340ecebb412d22247789e1a0582554182ae68568fcdd61650f2f6ed88b3738d0d7" ++
    "c0273582e2f295d79df1eaf6ecf561a0d2f62bf66504f2fc1103f910c9a652a0829cb74fb061c007510ab5ccd043f751" ++
    "0bacf924ba699e9d2552cf2b62342014aed84fed8b59a1e99953ac805d6165bfeac84276122feb3c50198eaae476e35c" ++
    "f19b15776df81cabafeb34bb95c107a0a1fa49bd10544b2312251ad80d5590d2d3f926bb5bd403f3042e2db7d2777983" ++
    "8322547f9bccafc3d4ceb81792585d39a789f254a2372cd6bf3283cd1581ac26b896b336bc4c366fe8b3dd9e80267e6f" ++
    "c22f6c01186c721e491d137c1ddf659d1ee0315383f83484f8998456df5f4412e4329d4450c42c7c772ee97b0ef0c745" ++
    "04c6df0304f9a1f3b6ecc2681efa996e2055db955dd5")

#guard rootBitPublicKey = highPublicKey.modify (N - 1) (· ^^^ 1)

#guard rootBitSignature.length = SIG ∧ rootBitSignature.take N = be N 77612 ∧
  rootBitSignature.drop (N + V * N) = highSignature.drop (N + V * N) ∧
  run (opened (rootBitPublicKey.take N) (rootBitSignature.take N)) =
    (rootBitSignature.drop N).take (V * N)

-- The verifier rejects it under that key: the digits sum to `T`, and the root reached is one bit away.
#guard !run (verify rootBitPublicKey (2 ^ H - 1) message rootBitSignature)

#guard run (rootOfAnySum rootBitPublicKey (2 ^ H - 1) message rootBitSignature) = (T, highPublicKey.take N)

-- The root is hashed into the digits: under that key, `highSignature`'s digits no longer sum to `T`.
#guard (run (rootOfAnySum rootBitPublicKey (2 ^ H - 1) message highSignature)).1 ≠ T

/-! ### Parts of the specification's key generation -/

/-- `P` of the full key, over every leaf index `0..=2^32 - 1`. -/
def P : Bytes := hex "0bb62b087b76e58b4cd6da255c4bca5c44a5"

def wotsPk0 : Bytes := hex "eb362fb9fbc2848b6af9d593dd29a987b0e7"

def wotsPk1 : Bytes := hex "7f87d07ce2f3143b0bc9814963f4ed3c5da3"

#guard run (keys 0 (2 ^ H - 1)) = P ++ hex "5cdfc8bf148ad139013209fdece30d131a32558d1e2fb9357d51f51d440170f4"

-- The first and last secret of the one-time key at 0, the one-time public keys at 0 and 1, their parent.
#guard (run (wotsSecrets P seed 0)).head? = some (hex "3b5be0251ab54e82da0d0187f2cbbcf3103a")

#guard (run (wotsSecrets P seed 0)).getLast? = some (hex "9879fed947faa3542a976424b0e7f1aa61f2")

#guard run (wotsPk P seed 0) = wotsPk0

#guard run (wotsPk P seed 1) = wotsPk1

#guard run (treeNode P 1 0 (wotsPk0 ++ wotsPk1)) = hex "8328b7e89a7b3255797a3f936b25f9c19153"

/-! ### Signing with the pruned key over `0..=1023` -/

/-- The node of level 10 above the leaf indices `0..=1023`, from `evm/xmss.py`. -/
def level10 : Bytes := hex "bd4b031769cf2ca1f627c87c93fc7f7ef357"

/-- The pruned key's surrogates at index `1` of the levels 10 to 31: SHAKE256 of the seed under the
address type `SURROGATE`. -/
def surrogates : List Bytes := run ((List.range (H - CACHED)).mapM fun k ↦
  surrogate lowP seed (CACHED + k) 1)

/-- The pruned key's nodes at index `0` of the levels 10 to 32: each the parent of the one below and
of its surrogate. -/
def lowNodes : List Bytes := run ((List.range (H - CACHED)).foldlM (fun nodes k ↦ do
  pure (nodes ++ [← treeNode lowP (CACHED + k + 1) 0 (nodes.getLastD [] ++ surrogates.getD k [])]))
  [level10])

/-- The pruned key over `0..=1023` as a secret key of the specification: level `10 + k` holds its
active node at `0`. -/
def lowSecretKey : SecretKey :=
  ⟨seed, lowP, lowPrf, lowPublicKey.take N, 0, 1023,
    (List.range (H - CACHED + 1)).map fun k ↦ [lowNodes.getD k []]⟩

-- Direct end-to-end check of `keygen` and `path` on the 3-leaf pruned range `2^H - 3..=2^H - 1`.
def highKey : Bytes × SecretKey := run (keygen seed (2 ^ H - 3) (2 ^ H - 1))

#guard highKey.1 = highPublicKey

#guard (run (path highKey.2 (2 ^ H - 1))).flatten = highSignature.drop (N + V * N)

#guard run (sign highKey.2 (2 ^ H - 4) message) = none

-- Direct check of a 2-leaf range straddling the `2^CACHED` boundary (`1023..=1024`), exercising
-- active-sibling lookup in `sk.upper` at level `z = CACHED`, and rejection both below `first` and
-- above `last`.
def straddleKey : Bytes × SecretKey := run (keygen seed 1023 1024)

#guard (straddleKey.2.upper.getD 0 []).length = 2

#guard run (do
  let leaf ← wotsPk straddleKey.2.P seed 1023
  let p ← path straddleKey.2 1023
  climb (treeNode straddleKey.2.P) leaf 1023 p) = straddleKey.2.root

#guard run (do
  let leaf ← wotsPk straddleKey.2.P seed 1024
  let p ← path straddleKey.2 1024
  climb (treeNode straddleKey.2.P) leaf 1024 p) = straddleKey.2.root

#guard run (sign straddleKey.2 1022 message) = none ∧ run (sign straddleKey.2 1025 message) = none

-- Direct check of a 1-leaf key (`first = last`).
def singleKey : Bytes × SecretKey := run (keygen seed 42 42)

#guard run (do
  let leaf ← wotsPk singleKey.2.P seed 42
  let p ← path singleKey.2 42
  climb (treeNode singleKey.2.P) leaf 42 p) = singleKey.2.root

#guard run (sign singleKey.2 41 message) = none ∧ run (sign singleKey.2 43 message) = none

-- The nodes reach the root, and the surrogates are the signature's path from level 10 up.
#guard lowNodes.length = H - CACHED + 1 ∧ lowNodes.getLastD [] = lowPublicKey.take N

#guard (chunks (lowSignature.drop (N + V * N)) N).drop CACHED = surrogates

/-- The base of the randomizer of `message` at `7`: the search starts from it. -/
def R0 : Bytes := hex "ce8844dae35a55d508b67f2f667aff315743"

#guard (run (keccak256 (lowPrf ++ lowP ++ FRAME ++ message ++ be 4 7))).take N = R0

-- The search of `sign`: 79 attempts, the randomizer `R0 + 78`.
#guard toNat (lowSignature.take N) = toNat R0 + 78

#guard run (randomizer lowP (lowPublicKey.take N) 7 message (toNat R0) 78 0) = none

#guard (run (randomizer lowP (lowPublicKey.take N) 7 message (toNat R0) ATTEMPTS 0)).map (·.1) =
  some (lowSignature.take N)

-- `sign` reproduces `xmss.py`'s signature: the one evaluation that rebuilds `2^10` one-time keys.
#guard run (sign lowSecretKey 7 message) = some lowSignature

end Tests.Spec
