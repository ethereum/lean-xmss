import Tests.Vectors
import Scheme.Spec

/-!
# The scheme on the vectors of `evm/xmss.py`

The scheme of `Scheme/Spec.lean`, run over Keccak-f[1600], on vectors of the Python signer
`evm/xmss.py`: the seed `80 81 … 9f` and the message `21 22 … 48`, whose search at the leaf index
`612` stops after 8 attempts (the fewest over the leaf indices `0..=1023`). `xmss.py` signs with
pruned keys (`keygen_range`), keys over a range of leaf indices whose `P` and randomizer's secret
bind the range and whose tree holds surrogate nodes outside it; the specification's verifier takes
them as any other key. The vectors: signatures of pruned keys over the leaf indices `0..=1023`,
`2^32 - 3..=2^32 - 1` and `0x04030200..=0x04030202`, signatures that only the sum check or only the root comparison rejects, parts
of the specification's key generation, and a signature of `sign`.

`#guard` evaluates the interpreted code of the scheme: one Keccak-f[1600] call costs about 1.6 ms,
and the one evaluation of `sign` (`2^10` one-time keys rebuilt and 8 attempts, about 273,000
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

def message : Bytes := (ramp 40).map (· + 0x21)

/-- The SHAKE256 call of a key over the leaf indices `first..=last`: its `P ‖ SK.prf`. The
specification's key is the one over every leaf index, `0..=2^32 - 1`. -/
def keys (first last : ℕ) : Perm Bytes :=
  shake256 (TAG ++ List.replicate 4 0 ++ be 4 first ++ be 4 last ++ adrs KEYS ++ seed) (N + 32)

/-- The verifier's steps without the length and sum checks: the digits' sum and the root reached. -/
def rootOfAnySum (pk m sig : Bytes) : Perm (ℕ × Bytes) := do
  let P := pk.take N
  let e := toNat (sig.take 4)
  let x ← digits P (pk.drop N) e m ((sig.drop 4).take N)
  let values := chunks ((sig.drop (4 + N)).take (V * N)) N
  let ends ← values.zipIdx.mapM fun (value, i) ↦ chain P e i value (x.getD i 0) (W - 1)
  let leaf ← th P (adrs WOTS_PK e) ends.flatten
  let top ← climb (treeNode P) leaf e (chunks (sig.drop (4 + N + V * N)) N)
  pure (x.sum, top)

/-! ### A signature of the pruned key over the leaf indices `0..=1023`, at `612` -/

def lowPublicKey : Bytes := hex "249b3f5c33cb7304617e77b817102e1ce1ee13220e61665e8237e574498b7d1612dcaaa81ca3b79e"

def lowSignature : Bytes := hex (
    "000002640b9d9652873f67565bcbcc02be136d80ae59a3c0346e9891080311a90dbee5b8bd92afc1378f6afb973019a5" ++
    "2dd4825a8f6229f6ea7474c419a7e40e861883734e6511d00966cbe4b1ac692342bf9ddabe525a5b93192a07aa74a486" ++
    "43099f6e7c7967d14dfd2d4f56401c945190350c506be7734a9637998059e35b07079c373ca1305ae22dd3c65db67b60" ++
    "c778a36942c21600dd4dc25f2ef1388b13f4f59f02ea93fb95f0ce7e7e770bf9b108ae28ab28bf55f6120708a9476548" ++
    "74478ed35e6fa7d4cd9bce6f691c6b456c4ee7a2448cde293f31ed80473b370388a30727a1c1038563bf9706d42aad0a" ++
    "e3e7a52614003e45e44e14da11b4f2d36283dd36f61eca8eb2f97cfde2ef288f658aa069ada4f0ffea56677a518543ef" ++
    "efcb001102d6259019abdb214f2c4be630b20c6b7a71d838ddf326c2ce50b81df810975dbef1d6fa0d9bc6a2b5de0b1c" ++
    "6957628f0aef709b5f23e6ae0c510cb7b17b7d0356184a589c1246fd95fdefd07c690a36c43a762dd415e6989779d3de" ++
    "24525530574750ef497ab01ce22e55f156cb4fa8287b67e468c74b5840c06426831401a8eac8bcb4f06dbd7d19349f9e" ++
    "a282683f3b4b4f3bfd117628848900e758ae8348f422e6df9f2904a0980d9d1b1f34a258f1b457bdffa50d10b788ca08" ++
    "d491f18ffd7dbe8f7a65213c02ffc14e6610cef77b3fc9f5cae056580c1afb0d03c710c313939cd69e3c0fa31a7e097c" ++
    "7df0d33e41cb8f749d1f13baf2b3d9282aeddd5a954a973ead3b27d8b96decd3736169a2041061117999dd62e2ba40bf" ++
    "45df43b9ac20b4e7075c906f98a23aa20ade9fe76e29569b9febeff25348d3999291585adf07f6fa3f332dd942687a42" ++
    "e3318c0b4cd385db0b361d9bd2438d546d610868336cddf5d1a011b49d976f73171b3f2f88af555705be339e665e5a83" ++
    "9cbfea6eee007ab5414647d27c0831f3c36825ee3242353b654e10ea4ed1763f78ae0b97690f987a44ee59502be3bf79" ++
    "cb7e42ffd357f167055a88c23f7eeef46b0cd72c2e4886cd502cea55173e8e58d30abd8dec54aa96758d5e1987560576" ++
    "fd29ad8a5d4bd03475bf2c711cd6152d769ea1f2c670854d2490e10e28a59d43fba9115a2ad36359647aa5892c84cea4" ++
    "50f93480bfc93bc20f5707bfc823c548dcaf5334ef2da509647e61ce2dec04bc8ba955214da59ccce564081c9ad49974" ++
    "51378743f4c2309c3073c4589bd8e2621266b228c4ae6bbe396303c4849ad5ac8d1486b184197fd638d1fbc53a23280f" ++
    "dd960438ec130910c1445db559412af893a15284e8303d50d5cad4dc219d30c225ad52b07774e0b61c81f061febf9306" ++
    "c69d258888ea2aad8619c3428be0a0dd54905e8ebb6221526f9c00e5c4890d3c12e7dfe599c6bcae005fd4f1667caef1" ++
    "65d2d5b5137d4fce1ae8b68eca159c673f3297fc7e7f9eac2f4d2eee8bebd29940b3029699060c33de38e6f75142e871" ++
    "87bd27d6c12a2ade10ab7f8b013a418c38227308c09915195f9cf96c45cd4d46ca5d12d0e2c70118b679a8b573fb8cf3" ++
    "381f31a8745d9515bc9603f00cc94520898d25d253f74be6d92a31f5b87f7c6343fbbc8c3e5b1adc62adec44c9d82c2c" ++
    "378b1b2a9ef81fff7c6853cda72d376f5a5dd454de2eaff3c690bb6b1554238573f2d14ee8b74988e8e65e2412a928e3" ++
    "b74a864b9251dae7ec1a149a3b4d1e6f4ceb80bbdc7a9c50f05dc0ba23cfd3145e8dc1df7b5cd458cbd46815b5f9f857" ++
    "c0afb5463512a3393edfe309f4d5604a2be5994700e01992eab869873b6af02a7db67da1a7be25d1a8b82a916661b8df" ++
    "255636f9fbc5a80cbb36e4d84713467409f8489e087ef4be65bcc51ffc5f06940714e1d531cddc31e9311b93ea44ba7e" ++
    "2fb1c5a6d88b623496d8f9be22ce56b943409e58557d51b577469a319e9944997c4b3b7e80199f07e4ad1618a8b43593" ++
    "58cb3037047e43deb1d8edeca2211bc183fa5dca79420fc61a08268667578b25a5723c66558b078320022e6d5aea3a0b" ++
    "63ada1094d3b59252d97ed49e0bf0c94ffd88ee8856f48804fe40b6e5cf1ec515668fc3d0f93f399b5692fa22b998932" ++
    "ad7edc4098079e835852a5b38d3bc761cb79621fe59192672bbac50adb232a0f9dd1ae2dfb3e650ec8a2108500d00105" ++
    "4ae783ac9457e33bc922710b15bc62818035633f61a240cfbdef58e8422cf92101a4c212941d1a6454a317e1c548cf15" ++
    "f4db0fcd97ac85842ea2c01d0562dc6f729f7437614c28bbe7594b2ea735158164851a58820b6d4e248a401f2a2b4eb9" ++
    "e64a20f416cfe906d3c021959d6d402d3c0013a1ae2b6173f793279f60f1ecc1217e011feaf48db85c43848ac27f86c7" ++
    "1a43adb51a4674c3bde614141f69e316363ca00dd946192b73908d972a73feae2cadd9b82b52a9db2e614dc9c9a46636" ++
    "eb06e723b891dc556b0d0acb2786306c8951b23dbe971f17d937124ee32050e744f6a67e629cb8999b76a95a4b955105" ++
    "ba382c78fe68c017779ab45a5cd2e33261ed14d044609dc06aa9bee7bec41370354d702f545f8d260ce953bc5e3129af" ++
    "b0a80b8853e6d63b87f8a024b90e946e8092c7a152a53d371b9aa1538740b2d008c9935df9f01c50aa22b18c6f22a45a" ++
    "62005d963bf1661a36380eb4384ba16e0262077ae2713bb85a035f223c52e7206a109a9ebcdfc4635df955fa65e9c54c" ++
    "71c2e8a4934b6ced281f5d42b0b353ed470c0cac83072e4a65954fc40e46f46ce06d036e6330de1bf2e2e87fee90e7e9" ++
    "a97e337ff949fcc901e74f945a896edccfa8ebb0299c8c1ebd9ffca1dc6e4f4cc7cc9e0170ae0b1c55a9d7c9f1e4b8fb" ++
    "569e2d65f0e919b491ac8864212daf0dff44cd26020644a824c73b3aef71c3af4b26f02ea7159f01a5e6a6d66d1d55fa" ++
    "0e2d7e34ddeaab36d4fccc6ef5cfe5eb502d5a0dd257efc27a7b5ce249ab6597e67adab1f7a1c279943d9f516e6e0bfe" ++
    "0d9c50ab0cb3452d8c1ffb869bfb9fb2f62dfe9a04f8ac021af977290e1e4ad66f55ece43380df08ea0996dea128444d" ++
    "c2358316bce26f57ebab65f34d5377b7dc1c1d88ae52b1aad718200bf248f9dfa031efda48ae6229947166b4ff9ef412" ++
    "bf8eceae8813ac3af819762073c11e925d1cdf3e31748f27a8e511e1708c2e5839e37f8540bb7a7490983e5a31a130ec" ++
    "3841ccf8b96318d3")

def lowP : Bytes := lowPublicKey.take N

/-- The pruned key's randomizer's secret. -/
def lowPrf : Bytes := hex "dea44d72c73a816bb5083bc19d6691181afdc11f53b8c887f837f8bd3bc70b37"

#guard SIG = 2264 ∧ lowSignature.length = SIG ∧ lowPublicKey.length = 2 * N

-- The pruned key's `P ‖ SK.prf` binds its range: the specification's SHAKE256 call with `1023` for `2^32 - 1`.
#guard run (keys 0 1023) = lowP ++ lowPrf

#guard toNat (lowSignature.take 4) = 612

#guard run (verify lowPublicKey message lowSignature)

-- Rejected: another message; one bit flipped in the randomizer, in a chain value, in the path.
#guard !run (verify lowPublicKey message.reverse lowSignature)

#guard !run (verify lowPublicKey message (lowSignature.modify 4 (· ^^^ 1)))

#guard !run (verify lowPublicKey message (lowSignature.modify 100 (· ^^^ 0x80)))

#guard !run (verify lowPublicKey message (lowSignature.modify (SIG - 1) (· ^^^ 1)))

-- Rejected: the leaf index changed to `613`, and to `612 + 2^31`.
#guard !run (verify lowPublicKey message (lowSignature.modify 3 (· ^^^ 1)))

#guard !run (verify lowPublicKey message (lowSignature.modify 0 (· ^^^ 0x80)))

-- Rejected: one bit flipped in the key's parameter, in its root.
#guard !run (verify (lowPublicKey.modify 0 (· ^^^ 1)) message lowSignature)

#guard !run (verify (lowPublicKey.modify N (· ^^^ 1)) message lowSignature)

-- Rejected: a signature, a key or a message one byte short or long.
#guard !run (verify lowPublicKey message lowSignature.dropLast)

#guard !run (verify lowPublicKey message (lowSignature ++ [0]))

#guard !run (verify lowPublicKey.dropLast message lowSignature)

#guard !run (verify (lowPublicKey ++ [0]) message lowSignature)

#guard !run (verify lowPublicKey message.dropLast lowSignature)

#guard !run (verify lowPublicKey (message ++ [0]) lowSignature)

/-! ### A signature of the pruned key over the last three leaf indices, at `2^32 - 1` -/

def highPublicKey : Bytes := hex "14bfbfbd68dd8b9c2a6a7742a8e607be430b851451f2156e879d5ccadff172e9e3eada9d0b6e1d4d"

def highSignature : Bytes := hex (
    "ffffffff3ec7471fca52fc6329ece4ebba711388cc29a8aa0a42964d6f9c4b0e3afa8947f167ba4e576e5adf52050bcf" ++
    "a982ca438134204d5f59b13b10fe2a133ca704880ad5d1ce40a8c6b41866bfeddd78bb230e78c205d916cfc9e2a48bac" ++
    "25d1aeefbabbdb58e7c62bd75daf9d82f06aa7427a4357e5de2ee93d07ae4c1949fb4245763e020ce5730efbb92c0830" ++
    "970987440e8ab348e752206b55c0169534440569b8eae8ddc6060e629c8257c056f5d683fdc3932f5d5c002dce415d38" ++
    "31ed8d2ddacbcd3adf86478b1a4a2742d45fbd5c46dc3bb8cdfb716a7fb0b892bd3ae07a6fad8e0c8339af5824d014a2" ++
    "89cb657ae9340925e38502461088587d9fc50d3a88744a0c94849e12c762fb0a70babf0e6150ea11144addb9ef4b60f4" ++
    "f912054a1d783c47b8528f1150634b8701f258e785f19cbbdbf2dfcd60f012eb52729187fe729d2686aa562f77b2d38a" ++
    "41f3fb5828f70be69f0a44d23bc40c3c3b14f317398bfb7607c3c30f241a4d97b576316f5f977782212341a3b2a2e8d6" ++
    "4f5740c04eb68079e34f643a7574838ed3785b22c0fed5a1ad7ae33549931f97a30359b62f00634c56df9e21b93fe5b9" ++
    "6181c2ff5d1ba8f58550fcf49bb8cb1f98969c26cae5a616aafeb029a99601f0c2fb0e430235baa762258d3c5f73ab11" ++
    "7614a098e0e26088f45f6cde8f921f41750ef6e47badf956d7971924862f61e23599139e36051377d5ff9c6cafc912e2" ++
    "56f27eeadf22435c4f40b59275f4c590c5973f17c0a586df62c13e064110fdcf64be7783b466f7da133a1e1b7c39f9a3" ++
    "bf3c5de9d2a6841a5d29d8d30785e67459d07b1ab4bf01706d393012b73d17c3a5b47fa662d08d1feee5f67499abc42e" ++
    "cad2b60df4af1473b0decaf8bc603d2d9bda4100e050196a664e78275a76b473ce89d93cb59d0159d6ba3a90776a79f2" ++
    "d93b126a2f7f4dcd5ee7fc69782ad36e2dfcf4613600a0b279380e07ab98eca3ffba1c5ca99cf5ec809df958e33c2690" ++
    "fb77c982eefb9dbda7a101d7327c0ccb3e5c80351823e8b60fcc9a860d3e7fee8068aff2d8cb8f9c1626beb4b9bda771" ++
    "b2f8fa8eee86785b0d34dc9944fd6c4ad97af5f6b7a847464128333eebe17e443192d017e6d9a49a618f8d1bc57e8fbc" ++
    "638a56721173bccb38c01fd4f31d5ac07f3ac055be31121a92ff5408898d15b123af883873d742801b4f201fa8de4d36" ++
    "48619ad5511fe7304e26d16815460a9acf08168ecb5c96ad76737792329fd9c5c0d5e9168e359b9207cf3ed9cade6bf1" ++
    "41f69fe978a017b71c0106ea1aa45c4c1c55b81e0d9536975227369404676661e0a63dabfd26976f555f38ace72a7470" ++
    "e305225aa729fde763211036baaf6068c4fea17af894c725ad62a889497c49ab3862b77e1f9c714b9e6b7818774aded0" ++
    "909e9e565c718822e6ce774962c0b9d18f645937566775fd846db0ec849eb82db1d17f99020b211b738ffab0fdf4717b" ++
    "3abcb84d5bbd36a6d7c42c31ae09428a5de0d59d873b290cf6b0ff1c0e9a975f6f347e5871cbfa47751f0d414f84cdef" ++
    "4ffa8e4663f10292666db72b5d9a3592fd62c382579db2f46a70a6a487b6dab5a76d1fcb3166111f3c03af3239bc6174" ++
    "4aee7a303ea023633a52090745e707066235f91f7c46879c810e81b79dcd0223345013b02dd0bdf295cb71332438946b" ++
    "1d7ad8920dbd6714a5ca409acb38a38e8441f56f1053eb5a9359df01955efe11cb2f86a34c61970a72472c97b8cde2f6" ++
    "f743710647448ceea21f04681d2cfc1cdf5187ae2f1d2a48eccc2ff8d6d0baa440b5f0464a1c63505f7a66efc23ef508" ++
    "ae5ffc39949720a9ca73237b4e454a352d00475468008e76aabc1b042d82d89f59b220d8be056cecdf181bc5df3d3758" ++
    "53d20132b7d1446f93a88735f143baf0dba99e321f94b10dec49b8710455f7aa94ed63c3fe386ebccf7d640bc512cad3" ++
    "edd4b8eb8b145228b25810834af04f77d3345a62334a6ebdcc11ac4615469ac74182abd5271182f2b190551b921a11ac" ++
    "044b08ee8aea50f616402661dd633ed881b0045b4aa878dbdf39c2ac9f308ab6c61c1c41e06dda603d64a0d6356ab599" ++
    "5ec9894f7c8c508f5f306a86d8eca93be66abba1a6143b98511df5259c71a63b82e2e659861310adf7743bd5906c3d5a" ++
    "8a719fcdffc9291ba0690bf6da4cddd61e4d16b468d34e719660f42adac01f4acb5bc808657130451593b6dfcf60af8f" ++
    "08d26ea17d76e1fe4183e93f7918676b8d7f00ee184516cd7e700b4cbfacb71e17a3327fc618df7c05c29e861c9aa90c" ++
    "4633ca7ddae6a52ff28d9a95fd5397ea96cd014baab7b6843fd1510e69ce8d0c182bc80bd51ff3af901ff41e3735a9fc" ++
    "1261ae8b035d484ff5ddb0c70679c49690d7ad2639f60a43d64b1efe6f80130b80716e22cbf72ee5b49c329a2767abd6" ++
    "a5a208f4105a57363f579285bfc34939fe23e685ad69f3c55c053141f7d6cdec1b8d4ab94056c3ff70b851f502aa13d4" ++
    "f9d30c92fd0aa34e959e9ec2d06b478caaac7f34051b661897140ad35937b127f6a6459c0f759940175314354cfb0741" ++
    "4c428a4b1c848f4ef58eabb0e6ba78712ae9caf1352d591b2cd86eaa46777ab4908a5a50253dda02b9c2e68460a08bc7" ++
    "c7f332a1349b2b099ca2ddfdd3e0af53917f3c95af518150120740e128c7c918049cdaa1efc51d92db41663b95ed76a2" ++
    "160584e89bfe2e1ada40b0b8a78d6548925a286cfb2989fe5ca2911d9ada8f38834845c7bc72cd2e0feb9713a511288b" ++
    "19466f75b1b81399ac0a978653951d2568d652b1a2d83285d47127e46c115efa48ba3b706e36c4e5d451a3b82b45bd6f" ++
    "97b093e32aa9c2cae53bf616ff58da4a59accc2927929519a2c13c6e4950401a293b068e6228bd9108a795a98b665452" ++
    "6da46e60d43ab75fddc0d864e6a97297bc32c868fdf164053291ebbf2b086e22123fcea8dfdad6a60937f64e75f91463" ++
    "b2a55614d94639b005dbfa7fd086d042d0941a626132379caf114e2c787f80318fa29d4b3a9faa624df1323e9ac2d5fa" ++
    "2ad3b8e8b1e4bc56f5f5daac86f85734ab284f15999908c5dbac002aadb157fd3a91d05aef33c7d808cbe41634f330d7" ++
    "0d251aac3c965e0a62902e30652d0d3e972204f9089ee24786afd891f13ea737aa86924e684ede59fcfb3e8aafe0b263" ++
    "e9fc674f4ec00a8f")

def highP : Bytes := highPublicKey.take N

#guard highSignature.length = SIG ∧ toNat (highSignature.take 4) = 2 ^ H - 1

#guard run (keys (2 ^ H - 3) (2 ^ H - 1)) = highP ++ hex "585f31250518bd5fcc29456cd7eb2cb9c0aab15e46739e1528564679549e07fe"

#guard run (verify highPublicKey message highSignature)

#guard !run (verify highPublicKey message lowSignature) ∧ !run (verify lowPublicKey message highSignature)

/-! ### A signature at `0x04030201`, whose four bytes differ: the byte order of the leaf index -/

/-- The pruned key over the leaf indices `0x04030200..=0x04030202`. -/
def midPublicKey : Bytes := hex "d4ff70e8036cc3abd0672fe66760c173364ac48217e2dd1941b15e128c51208b7ddede3ce7ca42c6"

def midSignature : Bytes := hex (
    "0403020137095336d37ebad6dea9ddc4a45ce8a4968da263cb569cf67a9a498f09b80de9cd84f0b3ce5fa83f1aa9ee00" ++
    "0ca38e1095adfe5bfc39f114f7d206f0dc63f93ac76fc63fd703665958941e68c11fc5f91d433db98c2e52af8cbdbc31" ++
    "8257e3cc6a54e12200e47f0625eeb4572a22792fb876843463e1a2f56e57925cfa121f855839ea99abec03e4022abb04" ++
    "e594b7b088246b88bfb908d0b8d8321170d8a6675f45b5fe379d0bcd103391303384545865fd5d2497f243916add6020" ++
    "baa83461c2e8cdf2f0d53e7419e12631081d1abb3f777fbe3946b227f12ca47f18dae5ef4881b8fd2b1950a6fed74973" ++
    "e943dc3509516c85a38d1ec54241bd1083ef046ae9fa5b7d30d2fb5d149e0d3adfcdec0e8e66b69e446d8a7f1e0ef8e8" ++
    "c669eb792900b543ef0372cfe89c177e46baf59fbf58d6250b319aee04bf89bacdf30ff922041a50c1bd1c2555b6022b" ++
    "c3aefc34313f9cea68c65772f9bf8c971f2cb28593be684417fe713e19bb4671e34cc12f1b5ace0fe656f6da8d5fdfa3" ++
    "a53cff6dd1b19e8f3ee29f9f2d0fa6f80848634731e4beb57f2ba636410ec720c4c65a226a650e7af7aaa6885dee19da" ++
    "9d36bad95fbdc19671a66044198c2a8624a64f6bcccbfe2d33e90bc414827bb26b9b5c0ed9aa73a786ba69a75521c429" ++
    "4c93ac320fd7a01f5308d54063924cc9f824d589d3cb35dc88b5720f54b9bd7b97267855c3e1ca22feb4396c5df3c707" ++
    "1dd8c9ae4d2b49e55972408a41186e31d4b403ea6c94970618a96ac0fc1d8428e5be5c0f807e6baf5f5ecb68eb539365" ++
    "deac56f0547ecff4f755b120cb6640bf8e16d2784a3fce0c2c9ab32598cd2bdead8289e540dbcfa2a97e703004f1c1ab" ++
    "1a8d8349593f32e44c38246f2dcf950b0b4dad954a03163dffd2d0512cb8618fb87ab2ffa0c9090438a40f1d3f4facf8" ++
    "82657cae21de69ef0d44aaf9673997c56344ce7854ce629e7cb0ef5bef0342aad838aad890cabc96e66b649a0c1b6960" ++
    "366cfc5abff84c727d89acd4b58981890750c6d45baec729cb97558f8c7ebb067049483f260985c9794fcbbeee021cc1" ++
    "6b78ccb2ad6ac8a61f44a5966e221f5f63df12359e315a71cdcf8ea70c63cd9c69b1b1996c6bc5b0205fc06f0fcc28f5" ++
    "90d8df64811a32c9e3dbf388954662b707539fd3c5f3f7a9050e150ddd110253e1f9ca99046153a6b5e5970bd635858f" ++
    "84a0abe8fca63f60f700fbbf48ddcac47bb08aca95c6b758ec61b487b09ae761a3db366af51442775757f0ecfa93a69f" ++
    "10b8f3d06d665613b701360ad21a23e0230582516dc2a9077e4df649b94d617ef30ce4ca99dadc3c5e747e645e0e6189" ++
    "ed0d369ee8f0eca16e208043eccfb956e870c1c8c1618a4e6f51411cdf8bc1c8f432f64a24eb174baf23b0d53aabf60f" ++
    "e6e9ab9deb2d26b26d10ed179b4476b72cd1ad39a1d840018c3e3fc0693a5d042ba30ceb425590b98a21c571b420dc6d" ++
    "512f07bac7a47027d6a495f18eaa9ea6a7234a711595e080cc0b5b55a02618dbca812c757f81081277cd4e8de30e4116" ++
    "049613bb5ffab12c55faa7b72c05ee6dba93c1c010f77b96e60b5028b219d0f75a558371a06b8303e56dc1e4e2fe2351" ++
    "d37232bc27a6a83fdc030087e89a028598d1355ff95762892b85dd30a9285f4e9d0381c0969491554741017f0d9fbe70" ++
    "86c1cd4f7a102fbb96c7bb2380cc8e81effd66cb08a6556e7f6eabac39319b909a65366d696f29b1fe85295cca9ea336" ++
    "482dee02b3062e92b198b2850cc09fc0592cda9141b692bc0bd21ea5faa6775c837a4897350506584d281acaeb8cd270" ++
    "faf7a3d54ff11b69657fe3eeafa3cd61c4335131a5cb30f302f281cf64c2d0341ef101a0c9326fb6dcb9201ad3a8dde4" ++
    "be7de69cb5720c78b95523749452da987b03ad9b9adb87aa274c99dee1e63e03e13dd8b29964085260b759bb0930913c" ++
    "d2faa5a23ca3c2a43a51d6c31a41ae89d38d0598d4137d206d4ff913ecda82c917c69816896ac92866c3b665cb2c3585" ++
    "c48649d4da7dbb68708606bc08e408abd3ad158298dff797abf0e1e9cbcda649d59018042b4cbf3a2912981667d38c71" ++
    "e0fd845168ed33c427365d670bbaa76151d8575092fd7dcc2e40a3361337bb6c0ca86d7ddba45a6628469fab3f0b7c13" ++
    "10e927cc73a4151a7b9d3654c1e5f2371caeb1b5f277a77e4ad1975da7449d5ec2e3e9fdefb1220d544f15b086fbb641" ++
    "106864e2411a687f84f38b38b6ae163c0ab036e7ae022868f4bbe59ea96523fe4e8d5195a3f460fd8ce6d89736fa9afe" ++
    "bf755b00e8d38a67e5a809f6c7e7efea61f6f3a491eaaf01f4b9fc7d258cecbc0e9fb360d6c7f506559d8653d9e698ed" ++
    "be1a673f9a080b206569669240b845ec4fc1a1ad4eca77177e570c87f04dfe8e2e355433ff45bbb805a5af8c6919cd55" ++
    "6b64bd31b97d45bcabb99066aaf84d3dcaf31e5eb77df0c3d1432d3c0d09f13a104e1bccb6d54f5497b31817e9a51cf5" ++
    "e05f3547b708646ce93a0de0a303f7a7d605c759fcec9f30a1934c151d00ef0d6a91c292b50a4cdaa76c535170e297f9" ++
    "1e8e215c47f2833545b0372b03d9271a53818df14a2930486ec0f86df4f226288f5213738c9ef09e55c4b9e150ffedf2" ++
    "c8bb4b62c727ad02552234b76076d01d7f74783a5cbff28a8d18610ba057df02e396a11b43b4e91d610d78b3341ed7b7" ++
    "caa90c69edccd25a3d5f263885b44697965dcd331351794f3d2d925f33bd4e8485b7c793a7cbc95d6d792baaded0e3c6" ++
    "d5c0501f4f5b11a7b8b787922dc0a809fb31cc8ee436685f9b4cafa070d49f55085a229b286d88991283f96002791b2b" ++
    "28dce07d608bab3630f8e627c00a5ce656905c2a2c95acbe8104e4b737dee3d1e6a704e3f9a6184b5cda45e7a34fc610" ++
    "ec93fa2b044781094560f78696dee01c6eabbe76355f61ad21113919369cc97d2c0b138ddf69c81ecc4ac1273d9ff101" ++
    "930fe6ad0978eb8c26c2bda6196199f76226ffcdfe01d28049e920c9741522287e0e17e7a5ddff6059bbd472dbdfbbbe" ++
    "8a899aa92e8dcb162e2530b9b8418653fb6cccb783cca92d66937acb237f039092c8a728f889f0c1757192a307aa854d" ++
    "a1c87dcdd72845a23c28f702696b18ce6e7e21c30c278f4d1c76c35cf3969bc26f7829bd7a531d58cb1679edec8651e7" ++
    "f305fd40f4c97778")

#guard midSignature.length = SIG ∧ midSignature.take 4 = [0x04, 0x03, 0x02, 0x01] ∧
  toNat (midSignature.take 4) = 0x04030201

#guard run (keys 0x04030200 0x04030202) = midPublicKey.take N ++ hex "896f13a035c67ed5980cc65e6c6f2458e0ae63b0a5bc4f0bdf9d52ab372843ed"

#guard run (verify midPublicKey message midSignature)

-- Rejected: the index with two of its bytes swapped (`0x03040201`, `0x04030102`).
#guard !run (verify midPublicKey message ([0x03, 0x04, 0x02, 0x01] ++ midSignature.drop 4))

#guard !run (verify midPublicKey message ([0x04, 0x03, 0x01, 0x02] ++ midSignature.drop 4))

/-! ### Digit sums `T - 1` and `T + 1`: only the sum check rejects -/

/-- `highSignature` with the randomizer replaced by the first from zero whose digits sum to `159`,
19980, and the chains opened at those digits. -/
def sum159Signature : Bytes := hex (
    "ffffffff0000000000000000000000000000000000004e0c0a42964d6f9c4b0e3afa8947f167ba4e576e5adfe2181650" ++
    "d335e468b694c365fef8a8bdf9610bec3ca704880ad5d1ce40a8c6b41866bfeddd78bb23859846b27e74e9cc7e5bb7a4" ++
    "9e7a752f8f17910920fb4540d5dbdf85d597caaed80e91c588fce6b207ae4c1949fb4245763e020ce5730efbb92c0830" ++
    "169e28f77a94654a3b2a9a9d1e0bb96fa24ebf4eb8eae8ddc6060e629c8257c056f5d683fdc3932fed19ad0ff71e77ad" ++
    "03fa9f84e60528ca1d4d03ae9b9f0edd0f85561993f510291513d16feecaf90dbf9f0b7adfef9f15c89ddf363d8dc9ed" ++
    "776883b2e9340925e38502461088587d9fc50d3a88744a0cf9be7d8654a0c143f4f4689de7b9ed312b56038db56f24e4" ++
    "476a3f1337220781d0d9980a7e91a3777bc702376d28f0e7f1e8ebe3bf6257d9ff826c880f2e50868afcd9f97848281d" ++
    "990c76f241c539239f0a44d23bc40c3c3b14f317398bfb7607c3c30fee10685cac57a63ebb307e9da6f4173569740766" ++
    "520a0761b28661315ef223e791f1e309fbf685a90de2bf3427324553804dcff8380c019c1a35ea9356df9e21b93fe5b9" ++
    "6181c2ff5d1ba8f58550fcf49bb8cb1f98969c26cae5a616aafeb029a99601f0c2fb0e430235baa762258d3c5f73ab11" ++
    "7614a0983ec7ff200b9ced8a0cf6a47d89325f43e2236fa09b347c965fdc96b31059b94ed11de9e58db8dfafafc912e2" ++
    "56f27eeadf22435c4f40b59275f4c590d3a0cf509c6fe4ec07c67108b6ebbc6747b69745e24e81896ef2a61e2a0f5b21" ++
    "d67d7c8949f4facc5a10b51d16542d47e3b197054a9ad54cad8092e3b73d17c3a5b47fa662d08d1feee5f67499abc42e" ++
    "cad2b60df4af1473b0decaf8bc603d2d9bda4100e050196a664e78275a76b473ce89d93cb59d0159d6ba3a90776a79f2" ++
    "d93b126a2f7f4dcd5ee7fc69782ad36e2dfcf4613600a0b279380e07ab98eca30567de5cdbf17c2f068ced0508495a52" ++
    "10d3e1fb80c849efcf81669643c3624e929676e65762f3e50fcc9a860d3e7fee8068aff2d8cb8f9c1626beb433775969" ++
    "b4d47dd72bbf496560e5cd6581091488966483ae0699e7254453751bb7bd8eadc778907e402fa8938828f5ceeebe94f9" ++
    "81515feb56465698cd7093af33f79f334fb602579c7147e09ded2c260044bd3926e4ed84605c6f871d8b560dd064b44d" ++
    "aea6553452e8b553bb78214d4adc10428b3cb8f9cb5c96ad76737792329fd9c5c0d5e9168e359b921429275a2d9fb8e3" ++
    "7a5fd3ca76377d8b719a0c0e4f4854a786e1a771cca47ec08fd2c7c646cde908e0a63dabfd26976f555f38ace72a7470" ++
    "e305225a1a7bc66cc3eba81027b9253b8c1223415e41efbbad62a889497c49ab3862b77e1f9c714b9e6b7818774aded0" ++
    "909e9e565c718822e6ce774962c0b9d19e33df6264f142a73e81fff9d3ae11fa8fa52d62020b211b738ffab0fdf4717b" ++
    "3abcb84d5bbd36a624b3e476f0bba17d742f608a34922eac24369a450e9a975f6f347e5871cbfa47751f0d414f84cdef" ++
    "268c01203d9651c9ad0fab71a4c648ab23549c29d4c4b56dfaf26720604043999d31095a530d7ecb3c03af3239bc6174" ++
    "4aee7a303ea023633a52090745e707066235f91f7c46879c810e81b79dcd0223345013b02dd0bdf295cb71332438946b" ++
    "1d7ad8920dbd6714a5ca409acb38a38e8441f56f1053eb5a9359df01955efe11cb2f86a34c61970a72472c97b8cde2f6" ++
    "f743710647448ceea21f04681d2cfc1c22a9cd1fd6199bd2366afea32ec2cfe3f86e0347ae535b6b1b6a0584efc3ec40" ++
    "14fa9b3f526bcecaca73237b4e454a352d00475468008e76aabc1b046f3a01abf2804ed9d71c47853be3b7ca5eb20444" ++
    "aa2d361df8550d6c5684e799bc8d27b31963414444a2889fd64bc6150703093b4cedf516257b42809261074b20be4f0f" ++
    "bd659ba61c38e1ecf5f3a4b0d3b439a26099b566559621471d368ea285bd29d64182abd5271182f2b190551b921a11ac" ++
    "044b08ee208f6b20387db1e377828868a99d30a9346bedb8d42afa5edb0cd97f32f06553cefc137cfdc1686d5aaa8ac4" ++
    "4f4be8faff05c3a568778c9589a8fe7895635b6883774a16a101f62512a688d039614438173d5fa5bfb5849dcf030ffe" ++
    "02cd846112a72dc9552f2e7753a9f0f98c0b99a2339f0dbc61c5faf13f41d494754b6e34519bec45c639f16d549b51e7" ++
    "6acaa70ad0c2b7f15ad1cdb15570a76944747fb6184516cd7e700b4cbfacb71e17a3327fc618df7c05c29e861c9aa90c" ++
    "4633ca7ddae6a52ff28d9a95fd5397ea96cd014baab7b6843fd1510e69ce8d0c182bc80bd51ff3af901ff41e3735a9fc" ++
    "1261ae8b035d484ff5ddb0c70679c49690d7ad2639f60a43d64b1efe6f80130b80716e22cbf72ee5b49c329a2767abd6" ++
    "a5a208f4105a57363f579285bfc34939fe23e685ad69f3c55c053141f7d6cdec1b8d4ab94056c3ff70b851f502aa13d4" ++
    "f9d30c92fd0aa34e959e9ec2d06b478caaac7f34051b661897140ad35937b127f6a6459c0f759940175314354cfb0741" ++
    "4c428a4b1c848f4ef58eabb0e6ba78712ae9caf1352d591b2cd86eaa46777ab4908a5a50253dda02b9c2e68460a08bc7" ++
    "c7f332a1349b2b099ca2ddfdd3e0af53917f3c95af518150120740e128c7c918049cdaa1efc51d92db41663b95ed76a2" ++
    "160584e89bfe2e1ada40b0b8a78d6548925a286cfb2989fe5ca2911d9ada8f38834845c7bc72cd2e0feb9713a511288b" ++
    "19466f75b1b81399ac0a978653951d2568d652b1a2d83285d47127e46c115efa48ba3b706e36c4e5d451a3b82b45bd6f" ++
    "97b093e32aa9c2cae53bf616ff58da4a59accc2927929519a2c13c6e4950401a293b068e6228bd9108a795a98b665452" ++
    "6da46e60d43ab75fddc0d864e6a97297bc32c868fdf164053291ebbf2b086e22123fcea8dfdad6a60937f64e75f91463" ++
    "b2a55614d94639b005dbfa7fd086d042d0941a626132379caf114e2c787f80318fa29d4b3a9faa624df1323e9ac2d5fa" ++
    "2ad3b8e8b1e4bc56f5f5daac86f85734ab284f15999908c5dbac002aadb157fd3a91d05aef33c7d808cbe41634f330d7" ++
    "0d251aac3c965e0a62902e30652d0d3e972204f9089ee24786afd891f13ea737aa86924e684ede59fcfb3e8aafe0b263" ++
    "e9fc674f4ec00a8f")

/-- The same at digit sum `161`: the randomizer 476937. -/
def sum161Signature : Bytes := hex (
    "ffffffff00000000000000000000000000000000000747090a42964d6f9c4b0e3afa8947f167ba4e576e5adfe2181650" ++
    "d335e468b694c365fef8a8bdf9610bec48fce28c98759578fd627dce6d7dc709d7969863cb2a5480212489a7b870ea7a" ++
    "ad2d9697999d525820fb4540d5dbdf85d597caaed80e91c588fce6b207ae4c1949fb4245763e020ce5730efbb92c0830" ++
    "169e28f77a94654a3b2a9a9d1e0bb96fa24ebf4e8e4e6ec75fc8673757564278c80688829e7ca189931a3b109a61fb98" ++
    "a92221b08071c8bb55c9abba1a4a2742d45fbd5c46dc3bb8cdfb716a7fb0b89218dc4d0be6af1b588d8f33461c0f13ff" ++
    "847dfc4e3b57125b793fd23847bd4e8938ffe59b046c9b0e94849e12c762fb0a70babf0e6150ea11144addb9711aad42" ++
    "cda30d825f06516ea8d7fad6ef1734e901f258e785f19cbbdbf2dfcd60f012eb52729187fe729d2686aa562f77b2d38a" ++
    "41f3fb5828f70be60019eb8e7c01859840224991c9e889713b66fdb7ee10685cac57a63ebb307e9da6f4173569740766" ++
    "4f5740c04eb68079e34f643a7574838ed3785b22bd81e8b2321a79b2a03f8e3d112b82a8b16e126d56df9e21b93fe5b9" ++
    "6181c2ff5d1ba8f58550fcf49bb8cb1f98969c26cae5a616aafeb029a99601f0c2fb0e430235baa762258d3c5f73ab11" ++
    "7614a098e0e26088f45f6cde8f921f41750ef6e47badf956e1b33d6bf09ce59d39f3b9aae70708b29a95f58883790a3d" ++
    "3ad8fe3eec4b4d4b1e40e5fb3205fa0d2fbae0bfa2cff4937654df74c21a8deb7e4adb351bfb609107dce968317a88d1" ++
    "bd2306c42156808f5d29d8d30785e67459d07b1ab4bf01706d393012d73bb1cd07f3e0e874ec6e5d5c6f5d308005a343" ++
    "1ac9eabb3ee3927ad5f8cdec431edaa7a5872be0f8a20e9bad4b5b57a4e743a96061f24c1b5e471b5ebc923c213fdaf3" ++
    "7209e3c625a16fc31d2bbdf538854a20f129f3af44422bcdaed3495d8d68c658733d695f7e0c0e579b059b6de22b5fbd" ++
    "94c7cd10eefb9dbda7a101d7327c0ccb3e5c80351823e8b6e5745a2b6025123c7bed6ce58f8e3107caea8925b9bda771" ++
    "b2f8fa8eee86785b0d34dc9944fd6c4ad97af5f6b7a847464128333eebe17e443192d017402fa8938828f5ceeebe94f9" ++
    "81515feb56465698e0e41d67871fd11b54ae1c99b5fa31abc097cd3e314b033b838d9c358806076222138b38479186d6" ++
    "04e02ecded6803ddf621bdab6451c123052d086ccb5c96ad76737792329fd9c5c0d5e9168e359b925ffb805b585069a3" ++
    "988b7e87502a3c06f7fbf8941aa45c4c1c55b81e0d9536975227369404676661e0a63dabfd26976f555f38ace72a7470" ++
    "e305225a34fdbac997f6d71801c8b9537c863c50091a6d6683f77fab398fcf3dd6f499449ddf30efb5dfc769d2fa14ab" ++
    "91c1217362472aaae10c33056512daf0a84c9fbf19dbd379f97c613952ed9c57f460dd43ae8683551d625a164cb11b99" ++
    "9368b62d3fa15690562b62bed05982779d02c9571ca5bbc613528c4d4949d6d9fde0e754d2ee7b359f9d5b57e8f158d9" ++
    "4ffa8e4663f10292666db72b5d9a3592fd62c382d4c4b56dfaf26720604043999d31095a530d7ecbda38caa7048fa9bc" ++
    "caa540cc60d78ed5732afce3c0e3e471f4183aff8a56529251f44d9bcf354cd8c94a0d879dddab3d40351898fba922d3" ++
    "c6892a6c0dbd6714a5ca409acb38a38e8441f56f1053eb5adc099b771a723ab44ba8a497d99d831ea33039fcfeb89ddd" ++
    "d216f662f9264246d10b47b2abec2f58a27f1d20e503052b219ecdf2e543203726c75eea86ae77b30d4b67f743467a28" ++
    "9206d0318b40d2a2ca73237b4e454a352d00475468008e76aabc1b04dd9ae1df16be7c270613972bc51301641002f924" ++
    "aa2d361df8550d6c5684e799bc8d27b31963414444a2889fd64bc6150703093b4cedf516257b4280cf7d640bc512cad3" ++
    "edd4b8eb8b145228b25810836174e70d8616ad2851bf12682ab97842a5dc6a074182abd5271182f2b190551b921a11ac" ++
    "044b08ee8aea50f616402661dd633ed881b0045b4aa878dbd42afa5edb0cd97f32f06553cefc137cfdc1686d356ab599" ++
    "5ec9894f7c8c508f5f306a86d8eca93be66abba1a6143b98511df5259c71a63b82e2e659921e82fd08db7919a4b20207" ++
    "4f49e382ac15160b552f2e7753a9f0f98c0b99a2339f0dbc61c5faf1da64cdc589f2663d441f4118b1350ad288fa2d7f" ++
    "08d26ea17d76e1fe4183e93f7918676b8d7f00ee99c9da4dfeea0a9a4fe0411d197f491f9907f06105c29e861c9aa90c" ++
    "4633ca7ddae6a52ff28d9a95fd5397ea96cd014baab7b6843fd1510e69ce8d0c182bc80bd51ff3af901ff41e3735a9fc" ++
    "1261ae8b035d484ff5ddb0c70679c49690d7ad2639f60a43d64b1efe6f80130b80716e22cbf72ee5b49c329a2767abd6" ++
    "a5a208f4105a57363f579285bfc34939fe23e685ad69f3c55c053141f7d6cdec1b8d4ab94056c3ff70b851f502aa13d4" ++
    "f9d30c92fd0aa34e959e9ec2d06b478caaac7f34051b661897140ad35937b127f6a6459c0f759940175314354cfb0741" ++
    "4c428a4b1c848f4ef58eabb0e6ba78712ae9caf1352d591b2cd86eaa46777ab4908a5a50253dda02b9c2e68460a08bc7" ++
    "c7f332a1349b2b099ca2ddfdd3e0af53917f3c95af518150120740e128c7c918049cdaa1efc51d92db41663b95ed76a2" ++
    "160584e89bfe2e1ada40b0b8a78d6548925a286cfb2989fe5ca2911d9ada8f38834845c7bc72cd2e0feb9713a511288b" ++
    "19466f75b1b81399ac0a978653951d2568d652b1a2d83285d47127e46c115efa48ba3b706e36c4e5d451a3b82b45bd6f" ++
    "97b093e32aa9c2cae53bf616ff58da4a59accc2927929519a2c13c6e4950401a293b068e6228bd9108a795a98b665452" ++
    "6da46e60d43ab75fddc0d864e6a97297bc32c868fdf164053291ebbf2b086e22123fcea8dfdad6a60937f64e75f91463" ++
    "b2a55614d94639b005dbfa7fd086d042d0941a626132379caf114e2c787f80318fa29d4b3a9faa624df1323e9ac2d5fa" ++
    "2ad3b8e8b1e4bc56f5f5daac86f85734ab284f15999908c5dbac002aadb157fd3a91d05aef33c7d808cbe41634f330d7" ++
    "0d251aac3c965e0a62902e30652d0d3e972204f9089ee24786afd891f13ea737aa86924e684ede59fcfb3e8aafe0b263" ++
    "e9fc674f4ec00a8f")

/-- The chain values of the one-time key at `2^32 - 1` of the high key opened at the digits of
`message` under the root `root` and the randomizer `R`. -/
def opened (root R : Bytes) : Perm Bytes := do
  let e := 2 ^ H - 1
  let x ← digits highP root e message R
  let starts ← wotsSecrets highP seed e
  let values ← starts.zipIdx.mapM fun (start, i) ↦ chain highP e i start 0 (x.getD i 0)
  pure values.flatten

#guard (sum159Signature.drop 4).take N = be N 19980 ∧ (sum161Signature.drop 4).take N = be N 476937

#guard [sum159Signature, sum161Signature].all fun sig ↦
  sig.length = SIG ∧ sig.take 4 = highSignature.take 4 ∧
    sig.drop (4 + N + V * N) = highSignature.drop (4 + N + V * N) ∧
    run (opened (highPublicKey.drop N) ((sig.drop 4).take N)) = (sig.drop (4 + N)).take (V * N)

-- The verifier rejects them, and the root they reach is the key's.
#guard !run (verify highPublicKey message sum159Signature)

#guard run (rootOfAnySum highPublicKey message sum159Signature) = (T - 1, highPublicKey.drop N)

#guard !run (verify highPublicKey message sum161Signature)

#guard run (rootOfAnySum highPublicKey message sum161Signature) = (T + 1, highPublicKey.drop N)

/-! ### A root one bit away: only the root comparison rejects -/

/-- `highPublicKey` with the last bit of its root flipped. -/
def rootBitPublicKey : Bytes := hex "14bfbfbd68dd8b9c2a6a7742a8e607be430b851451f2156e879d5ccadff172e9e3eada9d0b6e1d4c"

/-- `highSignature` with the randomizer replaced by the first from zero whose digits under the root
of `rootBitPublicKey` sum to `T`, 22404, and the chains opened at those digits. -/
def rootBitSignature : Bytes := hex (
    "ffffffff0000000000000000000000000000000000005784e2f281ea016fb9d802d3be8b2315bdcebaeede86e2181650" ++
    "d335e468b694c365fef8a8bdf9610bec48fce28c98759578fd627dce6d7dc709d7969863ed1f5dba2a1ab451b08e516f" ++
    "5cd6d45711987d00e7c62bd75daf9d82f06aa7427a4357e5de2ee93d738c17859d2e3804e8dc7ce284ff571c927940fd" ++
    "5f434c2a7929734741120f43909e84bbcee8798c36239a573894a6f7bb9c9f0e4f739032d184d5b3931a3b109a61fb98" ++
    "a92221b08071c8bb55c9abba1a4a2742d45fbd5c46dc3bb8cdfb716a7fb0b89218dc4d0be6af1b588d8f33461c0f13ff" ++
    "847dfc4ee9340925e38502461088587d9fc50d3a88744a0cf9be7d8654a0c143f4f4689de7b9ed312b56038de566cbed" ++
    "c62b065319416173d93641b321cb93827bc702376d28f0e7f1e8ebe3bf6257d9ff826c88fe729d2686aa562f77b2d38a" ++
    "41f3fb5828f70be6f0cbfbd98a9dc66a8ca16ef0e8b0c4da86f0a4e34e77a8d53793d01e8b825427aed1221eb8641892" ++
    "70ee84833392a9d02b6e12a14a717510d5064782c0fed5a1ad7ae33549931f97a30359b62f00634c56df9e21b93fe5b9" ++
    "6181c2ff5d1ba8f58550fcf4e25778d2d58bbc95d21318b7f3557db1b8cc738ac2fb0e430235baa762258d3c5f73ab11" ++
    "7614a09817e2f2e4e743bb2ade061e67514b515e2e6f500dd7971924862f61e23599139e36051377d5ff9c6cafc912e2" ++
    "56f27eeadf22435c4f40b59275f4c590c5973f17c0a586df62c13e064110fdcf64be7783b466f7da133a1e1b7c39f9a3" ++
    "bf3c5de9d2a6841a5d29d8d30785e67459d07b1ab4bf01706d393012a10130e7fec574ae84d4db6b279bb0425faae653" ++
    "6c18b7b57cc04a09369f3383b32e91488764f995e050196a664e78275a76b473ce89d93cb59d0159dd72fb00d72ae1cc" ++
    "e78d1bb491cd1ed0b6110238601bb433fd8d9609be1a8c8b719f3f059a500339d26e437971d31bb1f51d551dcea73866" ++
    "d48eba4ba24211d50aa7b4a786b773fb3df1226ed76556c3e5745a2b6025123c7bed6ce58f8e3107caea8925b9bda771" ++
    "b2f8fa8eee86785b0d34dc9944fd6c4aca7969456ff166d53066233612666c6a75810862de8debf1f308b0b6eba10507" ++
    "266ffb877041f3c0e0e41d67871fd11b54ae1c99b5fa31abc097cd3e314b033b838d9c358806076222138b38479186d6" ++
    "80807d1bb3f93acb3dc9a0d3b0dc8aaac9680980cb5c96ad76737792329fd9c5c0d5e9168e359b925ffb805b585069a3" ++
    "988b7e87502a3c06f7fbf8944ddff92e708151bf665bb59279958b8c6cd71d20e0a63dabfd26976f555f38ace72a7470" ++
    "e305225a1a7bc66cc3eba81027b9253b8c1223415e41efbb83f77fab398fcf3dd6f499449ddf30efb5dfc769774aded0" ++
    "909e9e565c718822e6ce774962c0b9d1f5366102ce22a688f3955d318144257dab5e4a2c039d0db5a3c7fc607a395bc8" ++
    "e494640c1277023624b3e476f0bba17d742f608a34922eac24369a454949d6d9fde0e754d2ee7b359f9d5b57e8f158d9" ++
    "882942215bf22068e072dd5f2db68b2e309896c68ad311c148dfaf1fad1974f8f57ce7e23a5073623c03af3239bc6174" ++
    "4aee7a303ea023633a520907c0e3e471f4183aff8a56529251f44d9bcf354cd80a6d510998dedeba143906c6e3529e7d" ++
    "27c9f36e1405dc2799b90139fca2cd8d6bdad446ab4385afc528555a5ed9487c8efbbed95a3d536c7bac515ffeb89ddd" ++
    "d216f662f9264246d10b47b2abec2f58df5187ae2f1d2a48eccc2ff8d6d0baa440b5f04686ae77b30d4b67f743467a28" ++
    "9206d0318b40d2a270988de4d5bb46d9db35abd06ba78804a79f2e14dd9ae1df16be7c270613972bc51301641002f924" ++
    "e964ff035ecdd6f5100f35294aac7947aa06b5207dcec6480051161e4940aae1e9711113aae9572bfcdf5b36977da86e" ++
    "3595f54b7d7a0bcf820f4341d3b439a26099b566559621471d368ea285bd29d6049e0c51f8c25a94f3a738afc7245ce5" ++
    "4a2406a5e79598a619ec54fe18fe9d3eb89dadca34c44e5ed42afa5edb0cd97f32f06553cefc137cfdc1686dfb27f712" ++
    "1db42f4a8ec59d6e10185726d197d0fde66abba1a6143b98511df5259c71a63b82e2e659173d5fa5bfb5849dcf030ffe" ++
    "02cd846112a72dc9d8254ed4008e2a35fe125250e30f4bb241c878313f41d494754b6e34519bec45c639f16d549b51e7" ++
    "08d26ea17d76e1fe4183e93f7918676b8d7f00ee184516cd7e700b4cbfacb71e17a3327fc618df7c05c29e861c9aa90c" ++
    "4633ca7ddae6a52ff28d9a95fd5397ea96cd014baab7b6843fd1510e69ce8d0c182bc80bd51ff3af901ff41e3735a9fc" ++
    "1261ae8b035d484ff5ddb0c70679c49690d7ad2639f60a43d64b1efe6f80130b80716e22cbf72ee5b49c329a2767abd6" ++
    "a5a208f4105a57363f579285bfc34939fe23e685ad69f3c55c053141f7d6cdec1b8d4ab94056c3ff70b851f502aa13d4" ++
    "f9d30c92fd0aa34e959e9ec2d06b478caaac7f34051b661897140ad35937b127f6a6459c0f759940175314354cfb0741" ++
    "4c428a4b1c848f4ef58eabb0e6ba78712ae9caf1352d591b2cd86eaa46777ab4908a5a50253dda02b9c2e68460a08bc7" ++
    "c7f332a1349b2b099ca2ddfdd3e0af53917f3c95af518150120740e128c7c918049cdaa1efc51d92db41663b95ed76a2" ++
    "160584e89bfe2e1ada40b0b8a78d6548925a286cfb2989fe5ca2911d9ada8f38834845c7bc72cd2e0feb9713a511288b" ++
    "19466f75b1b81399ac0a978653951d2568d652b1a2d83285d47127e46c115efa48ba3b706e36c4e5d451a3b82b45bd6f" ++
    "97b093e32aa9c2cae53bf616ff58da4a59accc2927929519a2c13c6e4950401a293b068e6228bd9108a795a98b665452" ++
    "6da46e60d43ab75fddc0d864e6a97297bc32c868fdf164053291ebbf2b086e22123fcea8dfdad6a60937f64e75f91463" ++
    "b2a55614d94639b005dbfa7fd086d042d0941a626132379caf114e2c787f80318fa29d4b3a9faa624df1323e9ac2d5fa" ++
    "2ad3b8e8b1e4bc56f5f5daac86f85734ab284f15999908c5dbac002aadb157fd3a91d05aef33c7d808cbe41634f330d7" ++
    "0d251aac3c965e0a62902e30652d0d3e972204f9089ee24786afd891f13ea737aa86924e684ede59fcfb3e8aafe0b263" ++
    "e9fc674f4ec00a8f")

#guard rootBitPublicKey = highPublicKey.modify (2 * N - 1) (· ^^^ 1)

#guard rootBitSignature.length = SIG ∧ rootBitSignature.take 4 = highSignature.take 4 ∧
  (rootBitSignature.drop 4).take N = be N 22404 ∧
  rootBitSignature.drop (4 + N + V * N) = highSignature.drop (4 + N + V * N) ∧
  run (opened (rootBitPublicKey.drop N) ((rootBitSignature.drop 4).take N)) =
    (rootBitSignature.drop (4 + N)).take (V * N)

-- The verifier rejects it under that key: the digits sum to `T`, and the root reached is one bit away.
#guard !run (verify rootBitPublicKey message rootBitSignature)

#guard run (rootOfAnySum rootBitPublicKey message rootBitSignature) = (T, highPublicKey.drop N)

-- The root is hashed into the digits: under that key, `highSignature`'s digits no longer sum to `T`.
#guard (run (rootOfAnySum rootBitPublicKey message highSignature)).1 ≠ T

/-! ### Parts of the specification's key generation -/

/-- `P` of the specification's key, over every leaf index. -/
def P : Bytes := hex "059e25c0304ba30b49f4852322b20664943b6aee"

def wotsPk0 : Bytes := hex "186cbc5cc088befbe79bbeddca6b4aacfe976a07"

def wotsPk1 : Bytes := hex "8a949a8cf259114c0c1bb12270fe9c70a0b751b0"

#guard run (keys 0 (2 ^ H - 1)) = P ++ hex "f65d140aed2cbab3b4ce7a1927063ab6605a059aabc0c502d4e948f0818976d8"

-- The first and last secret of the one-time key at 0, the one-time public keys at 0 and 1, their parent.
#guard (run (wotsSecrets P seed 0)).head? = some (hex "def237ff62257756cbcda2d8f886af504bda3bf0")

#guard (run (wotsSecrets P seed 0)).getLast? = some (hex "cdd3b4fbe3fb2b47f3ce8d0252f18bd5ae73e1de")

#guard run (wotsPk P seed 0) = wotsPk0

#guard run (wotsPk P seed 1) = wotsPk1

#guard run (treeNode P 1 0 (wotsPk0 ++ wotsPk1)) = hex "e47ab7bc43605302312db5a2cb5b8efdefc7c823"

/-! ### Signing with the pruned key over `0..=1023` -/

/-- The node of level 10 above the leaf indices `0..=1023`, from `evm/xmss.py`. -/
def level10 : Bytes := hex "9069281bf4a3ba838c951ea1360cb8f9e77f1f41"

/-- The pruned key's surrogates at index `1` of the levels 10 to 31: SHAKE256 of the seed under the
address type `SURROGATE`, which the specification does not use. -/
def surrogates : List Bytes := run ((List.range (H - CACHED)).mapM fun k ↦ do
  pure ((← secrets lowP seed 1 (adrs SURROGATE 0 (CACHED + k) 1)).getD 0 []))

/-- The pruned key's nodes at index `0` of the levels 10 to 32: each the parent of the one below and
of its surrogate. -/
def lowNodes : List Bytes := run ((List.range (H - CACHED)).foldlM (fun nodes k ↦ do
  pure (nodes ++ [← treeNode lowP (CACHED + k + 1) 0 (nodes.getLastD [] ++ surrogates.getD k [])]))
  [level10])

/-- The pruned key as a secret key of the specification: level `10 + k` holds its nodes at `0` and
`1`, the top level the root. -/
def lowSecretKey : SecretKey :=
  ⟨seed, lowP, lowPrf, lowPublicKey.drop N,
    (List.range (H - CACHED)).map (fun k ↦ [lowNodes.getD k [], surrogates.getD k []]) ++
      [[lowNodes.getD (H - CACHED) []]]⟩

-- The nodes reach the root, and the surrogates are the signature's path from level 10 up.
#guard lowNodes.length = H - CACHED + 1 ∧ lowNodes.getLastD [] = lowPublicKey.drop N

#guard (chunks (lowSignature.drop (4 + N + V * N)) N).drop CACHED = surrogates

/-- The base of the randomizer of `message` at `612`: the search starts from it. -/
def R0 : Bytes := hex "0b9d9652873f67565bcbcc02be136d80ae59a3b9"

#guard (run (keccak256 (lowPrf ++ lowP ++ FRAME ++ message ++ be 4 612))).take N = R0

-- The search of `sign`: 8 attempts, the randomizer `R0 + 7`.
#guard toNat ((lowSignature.drop 4).take N) = toNat R0 + 7

#guard run (randomizer lowP (lowPublicKey.drop N) 612 message (toNat R0) 7 0) = none

#guard (run (randomizer lowP (lowPublicKey.drop N) 612 message (toNat R0) ATTEMPTS 0)).map (·.1) =
  some ((lowSignature.drop 4).take N)

-- `sign` reproduces `xmss.py`'s signature: the one evaluation that rebuilds `2^10` one-time keys.
#guard run (sign lowSecretKey 612 message) = some lowSignature

end Tests.Spec
