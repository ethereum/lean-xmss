import Tests.Vectors
import Scheme.Spec

/-!
# The scheme on the vectors of `evm/xmss.py`

The scheme of `Scheme/Spec.lean`, run over Keccak-f[1600], on vectors of the Python signer
`evm/xmss.py`: the seed `80 81 … 9f` and the message `21 22 … 48`, whose search at the leaf index
`235` stops after 85 attempts (the fewest over the leaf indices `0..=1023`). `xmss.py` signs with
pruned keys (`keygen_range`), keys over a range of leaf indices whose `P` and randomizer's secret
bind the range and whose tree holds surrogate nodes outside it; the specification's verifier takes
them as any other key. `xmss.py`'s keys over the leaf indices `0..=2^b - 1` are the
specification's keys of `keygen seed b`. Over other ranges they are not leanXMSS keys: they serve
here to test the verifier at leaf indices that a key of `keygen` reaches only by hashing at least
`2^27` one-time keys, far more than a test can. The vectors derive several keys from one seed, for
testing only: an application must never generate two keys from one seed. The vectors: signatures
of pruned keys over the leaf indices `0..=1023`, `2^32 - 3..=2^32 - 1` and
`0x04030200..=0x04030202`, signatures that only the sum check or only the root comparison
rejects, parts of the specification's key generation, a signature of `sign` with the key of
`b = 10`, and the keys of `b = 0, 1, 2` with a signature of the last, whose path is rebuilt below
level `b < CACHED`.

`#guard` evaluates the interpreted code of the scheme: one Keccak-f[1600] call costs about 1.6 ms,
and the one evaluation of `sign` (`2^10` one-time keys rebuilt and 85 attempts, about 273,000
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

/-- The SHAKE256 call of a key over the leaf indices `first..=last`: its `P ‖ SK.prf`. Over
`0..=2^b - 1` it is the call of the specification's `keygen seed b`. -/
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

/-! ### A signature of the pruned key over the leaf indices `0..=1023`, at `235` -/

def lowPublicKey : Bytes := hex "249b3f5c33cb7304617e77b817102e1ce1ee13220e61665e8237e574498b7d1612dcaaa81ca3b79e"

def lowSignature : Bytes := hex (
    "000000ebaf3ac3ab6d0d350d502f220f925a039fb5ec108c2390dbaecb97c62afd09be6c74dff1a5b477c5c483ad8067" ++
    "4d80d7176f88b43243f85d6c5df18d0d887c93f29eca5f849b4092be8cfbaf83331b8087420f5aee9be4507fc9c66469" ++
    "d5ec9ad6ac00077839471ba32c4526b28e42b48f7c3c6f3c16f9e650494c35a860cbeb2833989f911ca2aa3f112a3692" ++
    "4b8d4a08f7bf5619bb707755295c91bdebc95d774a8708c1f2c415a94f61911187b11b80d63baa28df33cc31ea8af3ee" ++
    "508b178451165e1fc013e29ce13baa5624d9a5c7d883c2aa71cacf52d7c48e98482d57cd96d427d4f080c5653fad6f46" ++
    "01313ee5ccf8aae31abdba0c580e2c019c7998b19b34e1f9ebdf3521e9d30da725c57dc54d04dcda08f44304ffd00651" ++
    "f45d8045a4a266f84a4b17c74837f836163c8ef712aaca6f695f63dcbb5814f83776037de1c923e9de613765d219f9a9" ++
    "382889415ab5a8f8ef0f79205771c8ac605f6d22b3b59b84ed282662a05f03062693dce6de11664a778b67ae8e3c989d" ++
    "99b6036299a27c64843f7fd39ef7c9044b8b7c89d4af3c19e978b662636f53b9b834eb53fc37ebd2a4ec022e026f766f" ++
    "7a1d63a7b0f0e5a55e147f4729999f4879b34b1f6fc807ee1f49c788b86bee95c314f86e37e6df526d387126072ba1e6" ++
    "85c98ae551d505222ad657af49b79bc9341291e0ae769a1d2eeb8987c7c4e40f42b7a707c87d65d5fb141490161bd629" ++
    "9436ff7fc60e3295c9e3fa2729086dce5d295767715202e1d59370514aa30d875d1cfd243327ab60ee4be39e5a8d1111" ++
    "85c28b8f8a55aec163c3a9aeefc5e71762c24c4ed33101cdc6319da1725faef5ad27a5b63435d5a7ba448d227007ba0f" ++
    "94f476cf5a8de46fcc9d755b17f55112626e2a31b51c66ca79d8d5b09c7ed33e6d2df2ef63d1a5946ce8fb9146ceed77" ++
    "9badbb9a60cbfcb715976971ce72844fe9df26eb544f8a6221665639051b318729ae3b58d954dd422310d207bf8455eb" ++
    "0c9b1d3c6f0a223bede076fcadcc98a9c37b8580b8aa7db4b0e6efcb681944eac4a1e6ba7e482ee9af2a8f64e0836ff2" ++
    "2223a1e2a3e3a887ee408c7635869d6d9a17d557ef046a4850ceb4421092efa218ac55937bfc072d9e1acf3f8e2bb8e2" ++
    "c5221a134c7ade3f26a898d8c8188ac116ea96952d58739f85a4c43cd1012423ec069062bf4dfe885285d9cba6d5116b" ++
    "1b79d729d79c3c0daf9e2f1658e3916410a26f83e5f7f919e8e1cf60b8124227f4edf7cda56e7890ac4a727a218d6a69" ++
    "c9fb7b16a59a1215c9dc8b2544453415bf28953cd5496e0f5f5c6f7f2f375c9c2edbf8d805b86f92cf6b2b687576d2da" ++
    "8647ee480fcbca7be8e4133dbe540390529eb474b5171b69a26e9b192c8eac6b1fb6a45d2865aab596c04a7718f6bca9" ++
    "c6fe351dd2673f3085b22f801f7e6b4a3b3f370f73e9d70416d565240d59a09ea0152e949332ca4b390b54cdba54a388" ++
    "f2fa46b4e583a0a4d05e8eba248ac41f0cf03b54f4da1db4c3b35d291513e46399777484ab9299942f3280eda8542f1d" ++
    "ffc4b98086101dd70d76c1e38283f7f218fb2fd4700344ebbdb469ee2418a6d3d7c2bc609b8fb2cc1f41bcc4e085e064" ++
    "adf12062e25542754efeb3963810b0086ace72d1027b0ced1fedb2c8d08947615bff45f2a7edce87eedeede675eeaa95" ++
    "95a56f13e9d2f444c94a5aff01cd8c23af943a66d02b9a4098a4891a195a0cc230f8f8bb6014ff7747d60645eb181031" ++
    "1b09e4765e3f1d45e8c3ae44e5a8a1995c2b0021826dc92a5e90cf25d2b77e754c476611f2da48123285d8f6549870d1" ++
    "6203bc046ee7464444f3354fd8d21c64ebc8b06a8eb0d1be5974cdad4ec4852eef96968beaef04d86df34cb815b435be" ++
    "1a2f5ab8a50fbad6f12645bb9ad5bc19582cd9743e6920991e02bc2a9fd5c810ce620ef8b4a08c826286d430a07227ce" ++
    "2f443c6715b635dea54b3db4899d619414de6df6aec4fc8475d2dc0f6acc769d0df88d1a4d5076eebd1e68bdc403f7e1" ++
    "490ed10bf4650df6c25039eed644e2e0ad51e9889779857604ada6156a856af152a2bc52374b50faa0cdf58cb8ff7266" ++
    "927f1935b904ddb8f3c000ff580c3c105d7aa56fdfc5508e544762bce628141706075243fd309ba74e7e576e43f89e64" ++
    "79ba1a538237232cce92dc4e230ba9953f4a4b569593e61c1c5963ccff02d1164e7dcc7bccba266bab7aa8311a1bbebc" ++
    "ea149e05005ff0bd9b1e67c2989cebf23669d66dca5067e1f919316b350123b1a7be2ff4162ff13da64bd582e88cff10" ++
    "a3c4d01fbfff4482012545c50db4b143b7ed709c1added0b229510a312934d207df05afd1a46097ebdecefc27d2232b8" ++
    "27e36889b0134d767e82969af2fa5c67678e9dc8cddd06055e408e6672933a48ef4875b884c8519c3ff36e675ecbd90b" ++
    "e0e474e6b137b89cf42507ff9eafd5b2f5f7a7e0f6feb6cdb275bc64b7bd9a82183ce38a9f0a58d3a1e35625b1433b7f" ++
    "a6e05a74a2a46fa171216bb816232cbb0976794edb9d16bbf517873ca2a5baeadf0ab89383177640517633559c84de1a" ++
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

-- The pruned key's `P ‖ SK.prf` binds its range: the SHAKE256 call of `keygen seed 10`.
#guard run (keys 0 1023) = lowP ++ lowPrf

#guard toNat (lowSignature.take 4) = 235

#guard run (verify lowPublicKey message lowSignature)

-- Rejected: another message; one bit flipped in the randomizer, in a chain value, in the path.
#guard !run (verify lowPublicKey message.reverse lowSignature)

#guard !run (verify lowPublicKey message (lowSignature.modify 4 (· ^^^ 1)))

#guard !run (verify lowPublicKey message (lowSignature.modify 100 (· ^^^ 0x80)))

#guard !run (verify lowPublicKey message (lowSignature.modify (SIG - 1) (· ^^^ 1)))

-- Rejected: the leaf index changed to `234`, and to `235 + 2^31`.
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
    "ffffffffdaf4f6744898d06dabeb69f0c22b291ca591e1abe2f281ea016fb9d802d3be8b2315bdcebaeede86994db450" ++
    "0e939684d72526a5784452c7395f4ea4106b052d3f3da9a52cecd3cd70b4252e28a95076ed1f5dba2a1ab451b08e516f" ++
    "5cd6d45711987d0020fb4540d5dbdf85d597caaed80e91c588fce6b207ae4c1949fb4245763e020ce5730efbb92c0830" ++
    "5f434c2a7929734741120f43909e84bbcee8798c8e4e6ec75fc8673757564278c80688829e7ca189931a3b109a61fb98" ++
    "a92221b08071c8bb55c9abbac2a216b20ac308159824a8aa0bd413d52c50fac60823a6bf52adc8e9b9c34890b8697448" ++
    "60bf19e33b57125b793fd23847bd4e8938ffe59b046c9b0e94849e12c762fb0a70babf0e6150ea11144addb9711aad42" ++
    "cda30d825f06516ea8d7fad6ef1734e97bc702376d28f0e7f1e8ebe3bf6257d9ff826c88fe729d2686aa562f77b2d38a" ++
    "41f3fb5828f70be69f0a44d23bc40c3c3b14f317398bfb7607c3c30fee10685cac57a63ebb307e9da6f4173569740766" ++
    "4f5740c04eb68079e34f643a7574838ed3785b22bd81e8b2321a79b2a03f8e3d112b82a8b16e126dd5cf13ac5089686b" ++
    "db41d020341c634ea5b2f1dfe25778d2d58bbc95d21318b7f3557db1b8cc738ac2fb0e430235baa762258d3c5f73ab11" ++
    "7614a098e0e26088f45f6cde8f921f41750ef6e47badf956d7971924862f61e23599139e36051377d5ff9c6c83790a3d" ++
    "3ad8fe3eec4b4d4b1e40e5fb3205fa0dd3a0cf509c6fe4ec07c67108b6ebbc6747b69745c5a9661f9eaa71f154f77820" ++
    "cf31a8c15eab4cb75a10b51d16542d47e3b197054a9ad54cad8092e3b73d17c3a5b47fa662d08d1feee5f67499abc42e" ++
    "cad2b60df4af1473b0decaf8bc603d2d9bda41002bb984631cceb113e8d6c06707ead4683dbcfc757fa02e55f3527b4a" ++
    "aed69b56355e6734cf69356c601bb433fd8d9609be1a8c8b719f3f059a500339d26e437971d31bb1f51d551dcea73866" ++
    "d48eba4ba24211d50aa7b4a786b773fb3df1226ed76556c3e5745a2b6025123c7bed6ce58f8e3107caea8925b9bda771" ++
    "b2f8fa8eee86785b0d34dc9944fd6c4aca7969456ff166d53066233612666c6a758108628950f4a4e1a7369ae61977b6" ++
    "c71b9c1cf283124638c01fd4f31d5ac07f3ac055be31121a92ff5408898d15b123af883873d742801b4f201fa8de4d36" ++
    "80807d1bb3f93acb3dc9a0d3b0dc8aaac9680980cb5c96ad76737792329fd9c5c0d5e9168e359b921429275a2d9fb8e3" ++
    "7a5fd3ca76377d8b719a0c0e4ddff92e708151bf665bb59279958b8c6cd71d20099851bd5278db1ed9bce9188b5a73de" ++
    "120e268f34fdbac997f6d71801c8b9537c863c50091a6d665dabab54711a24211d013a1e81e371f0413621ed774aded0" ++
    "909e9e565c718822e6ce774962c0b9d19e33df6264f142a73e81fff9d3ae11fa8fa52d62ae8683551d625a164cb11b99" ++
    "9368b62d3fa15690351cf304f9b02bcdad3362639b98b8230dd1d04445269915affabe8aecd57ffa52d0dc33304dc454" ++
    "4ffa8e4663f10292666db72b5d9a3592fd62c382d4c4b56dfaf26720604043999d31095a530d7ecbca6f6e4688328e69" ++
    "51ffea19b21a70cd20dcdaab70c57a6bb075f5c167b7abf0b124a75cde1c80f430ae5cb48a45c014d4aab9c7b49a2124" ++
    "8ae6cb2b0dbd6714a5ca409acb38a38e8441f56f1053eb5ad8e2de67d44f42522bbb57332f9a683660cd72d4f2cb3588" ++
    "1a9648a3b88a8930ca9e9a7da9c1263a22a9cd1fd6199bd2366afea32ec2cfe3f86e034786ae77b30d4b67f743467a28" ++
    "9206d0318b40d2a2ca73237b4e454a352d00475468008e76aabc1b046f3a01abf2804ed9d71c47853be3b7ca5eb20444" ++
    "53d20132b7d1446f93a88735f143baf0dba99e3244a2889fd64bc6150703093b4cedf516257b42809261074b20be4f0f" ++
    "bd659ba61c38e1ecf5f3a4b06174e70d8616ad2851bf12682ab97842a5dc6a074182abd5271182f2b190551b921a11ac" ++
    "044b08eee79598a619ec54fe18fe9d3eb89dadca34c44e5ed42afa5edb0cd97f32f06553cefc137cfdc1686d97fcb819" ++
    "f2d84c3af8c5d50825a4cd74a751db5595635b6883774a16a101f62512a688d039614438921e82fd08db7919a4b20207" ++
    "4f49e382ac15160b552f2e7753a9f0f98c0b99a2339f0dbc61c5faf1dac01f4acb5bc808657130451593b6dfcf60af8f" ++
    "ab4f64b2eda2388c5ed71f5ea7e1aab05cb01ea1184516cd7e700b4cbfacb71e17a3327fc618df7c05c29e861c9aa90c" ++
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
    "04030201ea6ba7e841e852162fb2e3d662a3c1da9b510667cb569cf67a9a498f09b80de9cd84f0b3ce5fa83f1aa9ee00" ++
    "0ca38e1095adfe5bfc39f114f7d206f09da97cbd0d5f03ab91ff921607917adef550c37d9ee29b9aff93fcee5297ba71" ++
    "5b5faa24f715c9423e3311d99bc9d5acab37b1de829c0761232949ee6e57925cfa121f855839ea99abec03e4022abb04" ++
    "e594b7b088246b88bfb908d0b8d8321170d8a6675f45b5fe379d0bcd103391303384545865fd5d24823b1ea0b8ffe7f0" ++
    "6f9536beb00029b9a0ab8b720694edf3605a65a3f4bba41f4a5bc701c80e3138864dbde8215bcfdd11824fe7df3923fe" ++
    "b13345755a28facdb6a9d235f659dbd38df2667d219fb03a416801c201ea536b1890e1317b43a0179f349427dcdba95e" ++
    "a9474ff63eda71bc9ac033c657e8f39c6f57bbb80b308c62f14101d6ce9dc77bcf62925122041a50c1bd1c2555b6022b" ++
    "c3aefc34313f9cea68c65772f9bf8c971f2cb28593be684417fe713eb60558acced654f4c5048b283e95448b7c76ffb9" ++
    "a53cff6dd1b19e8f3ee29f9f2d0fa6f80848634731e4beb57f2ba636410ec720c4c65a226a650e7af7aaa6885dee19da" ++
    "9d36bad95fbdc19671a66044737c3aba0299d5c5ea5d19c6b54becf612f9186c40003b07c1362f836b36ca4d43fba7ce" ++
    "4fd62ba58acca21fc17f2d795b6f5161722a5fdba7fade605300649291422ed7b17e9268fe30946dc9cb4359d0e88316" ++
    "63c421d93270606e5ceb9cc64ad5ca8149826dd88aeb832c76996f88eaf6938361a4094239d6918c751c0434fcacf791" ++
    "3eba079bc8154f9ecacdcc8aa825c5ccc6fea44cb5bf4aaafe7982244801423561f22d9acc19ad0ecdda6a8e87e66e1f" ++
    "1a8d8349593f32e44c38246f2dcf950b0b4dad954a03163dffd2d0512cb8618fb87ab2ffa0c90904318b6305114218af" ++
    "5c9dfc39111c91b4a4faefcf21ca8215cec054cf2816f166e84e20d74a50cc86689eea22a11403f6259694c24915fadf" ++
    "a2a0a2057ad261c8fbe10086c2d127f2fe2125cb185804a0cb97558f8c7ebb067049483f260985c9794fcbbe83583fe2" ++
    "7bfb02dbe49408caa71fcd0091f4347463df12359e315a71cdcf8ea70c63cd9c69b1b199a27ed9bb084e6df226ba747e" ++
    "08ebb1cbdbc3613007260c33b27a4ba2d9b37a6a506b60256692fd985a888aa656d2e1311a00387c9fbd28ed0e93247c" ++
    "84a0abe8fca63f60f700fbbf48ddcac47bb08aca97bc48d3ad89cd5a718beef3b253230b4fdf24925757f0ecfa93a69f" ++
    "10b8f3d06d665613b701360ab9acfb583dab30cd70555e4e2b953cd19015281dfe9e3629ddd70cbba24de97d279e4875" ++
    "38c6fe67d691246d4c7a17c818126e4546a9fde831ca35249a110e5bbac2c69f308bef6725927d122ed0e9b3d00b713f" ++
    "360a6b59c2713740eac34173348c8cd12cd1ad39a1d840018c3e3fc0693a5d042ba30ceb66d7cc33510e71942747e170" ++
    "c9cc3cc3f1547c34268c42cbcaefad13eab3e4d7348f2be607c4ad8ea15dc40b139ffadee5afec4111bcbe25b3b96d90" ++
    "049613bb5ffab12c55faa7b72c05ee6dba93c1c010f77b96e60b5028b219d0f75a558371a06b830395ec16eade8ab6dd" ++
    "4ed2729964a720b544a3cb6230997f00341998459591d82c994b736074a558f159ca030593ef0847bf80eafb17994b20" ++
    "bff177e816c0b8f7ce4baf8f91df8a890e8dcf0e2f4942aeb9b63ce67f0641d808b7dc3c5756fbb9e7b3005cfa2d64e4" ++
    "004e113d3f1f493ef741d6dcb476d0e52b5b56aa26c1fd856015de6148f1878341e0420e4d679539a3562928943452c2" ++
    "1eedd07ddcf87474657fe3eeafa3cd61c4335131a5cb30f302f281cf26f4c462391248c5e0ea94aa91a8e498e95409ad" ++
    "be7de69cb5720c78b95523749452da987b03ad9b9adb87aa274c99dee1e63e03e13dd8b29964085260b759bb0930913c" ++
    "d2faa5a23ca3c2a43a51d6c3207ef51a418d8fa78f0f4928b5e943de06db6669733c74f8499ab10155ad0f550ef8fdde" ++
    "ac595e95da7dbb68708606bc08e408abd3ad158298dff797abf0e1e9cbcda649d59018042b4cbf3a29129816c9302532" ++
    "37a2d108e513eb1f1b25ed70fa165e2d9d7fe0375f9e1904038f92f3286902edb91c275edba45a6628469fab3f0b7c13" ++
    "10e927cc73a4151a86a68a86221da7b3e9242bebc7182a3cce9d7211a7449d5ec2e3e9fdefb1220d544f15b086fbb641" ++
    "1131d2c049af3d77f802c7f046ed49e5f8bc46682b51de7fc25ef037aa2a6bde92288a1fc7ca18af8ce6d89736fa9afe" ++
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
51648, and the chains opened at those digits. -/
def sum159Signature : Bytes := hex (
    "ffffffff000000000000000000000000000000000000c9c053de79de5cb336ea5c12d98eb590c65dbe31c0a1994db450" ++
    "0e939684d72526a5784452c7395f4ea448fce28c98759578fd627dce6d7dc709d7969863859846b27e74e9cc7e5bb7a4" ++
    "9e7a752f8f17910920fb4540d5dbdf85d597caaed80e91c588fce6b20a47bd4fa244bad3bdc0def22b4fad4631ea40d1" ++
    "5f434c2a7929734741120f43909e84bbcee8798c8e4e6ec75fc8673757564278c80688829e7ca189931a3b109a61fb98" ++
    "a92221b08071c8bb55c9abbac2a216b20ac308159824a8aa0bd413d52c50fac60823a6bf52adc8e9b9c34890b8697448" ++
    "60bf19e33b57125b793fd23847bd4e8938ffe59b046c9b0ef9be7d8654a0c143f4f4689de7b9ed312b56038de566cbed" ++
    "c62b065319416173d93641b321cb93827bc702376d28f0e7f1e8ebe3bf6257d9ff826c88fe729d2686aa562f77b2d38a" ++
    "41f3fb5828f70be60019eb8e7c01859840224991c9e889713b66fdb7ee10685cac57a63ebb307e9da6f4173569740766" ++
    "520a0761b28661315ef223e791f1e309fbf685a9c0fed5a1ad7ae33549931f97a30359b62f00634c8ba226dcea32058a" ++
    "819135fb00acc465c73213f5f628e5927f77dcca833c3ae820437a8477948a7af96b360cd9ed7c6cd1ba102cef0a805a" ++
    "229330eceb6db20e74232610d74e80eb4bcbc229b17d76f1e1b33d6bf09ce59d39f3b9aae70708b29a95f5885683f58c" ++
    "a41fd50619afe93b3d6d1f1d81e69919d3a0cf509c6fe4ec07c67108b6ebbc6747b697451bfb609107dce968317a88d1" ++
    "bd2306c42156808f5a10b51d16542d47e3b197054a9ad54cad8092e3840a5498f41692b04f8e8f735562a6ed039ecdd0" ++
    "cad2b60df4af1473b0decaf8bc603d2d9bda41008aa6248e0a5f96d309e23b7d790ab984387d890fd6ba3a90776a79f2" ++
    "d93b126a2f7f4dcd5ee7fc69601bb433fd8d9609be1a8c8b719f3f059a500339733d695f7e0c0e579b059b6de22b5fbd" ++
    "94c7cd1035d74b63568b8ef8bdcb3b4bd0236ad971a307a70fcc9a860d3e7fee8068aff2d8cb8f9c1626beb4b9bda771" ++
    "b2f8fa8eee86785b0d34dc9944fd6c4a9b6f7621cf23231828840e425431e7ff2c204d1bde8debf1f308b0b6eba10507" ++
    "266ffb877041f3c0e0e41d67871fd11b54ae1c99b5fa31abc097cd3e302620aadb53ce7861c74003ed7e2af60843456b" ++
    "04e02ecded6803ddf621bdab6451c123052d086c05a92ffe8903f28a68890cf364f6babc7babb1be07cf3ed9cade6bf1" ++
    "41f69fe978a017b71c0106ea4ddff92e708151bf665bb59279958b8c6cd71d20e0a63dabfd26976f555f38ace72a7470" ++
    "e305225a309a06d42d83709719e9273114f56c14050dcfa0ad62a889497c49ab3862b77e1f9c714b9e6b7818774aded0" ++
    "909e9e565c718822e6ce774962c0b9d1a84c9fbf19dbd379f97c613952ed9c57f460dd439caa40abb7ae32e462ae47bc" ++
    "01f6397421542ce8562b62bed05982779d02c9571ca5bbc613528c4d0e9a975f6f347e5871cbfa47751f0d414f84cdef" ++
    "4ffa8e4663f10292666db72b5d9a3592fd62c3828ad311c148dfaf1fad1974f8f57ce7e23a507362ca6f6e4688328e69" ++
    "51ffea19b21a70cd20dcdaab45e707066235f91f7c46879c810e81b79dcd0223c94a0d879dddab3d40351898fba922d3" ++
    "c6892a6c0dbd6714a5ca409acb38a38e8441f56f1053eb5a9359df01955efe11cb2f86a34c61970a72472c97d4eda08f" ++
    "91f08f17047d0a8402ecbb0f3d69d811cf11ba6154eca9f849bace16e9fc5f84e5f1d10eae535b6b1b6a0584efc3ec40" ++
    "14fa9b3f526bceca7ef5530ac697c16f450f31aa40093094d1dbb3c32d82d89f59b220d8be056cecdf181bc5df3d3758" ++
    "e964ff035ecdd6f5100f35294aac7947aa06b52044a2889fd64bc6150703093b4cedf516257b42809261074b20be4f0f" ++
    "bd659ba61c38e1ecf5f3a4b0d3b439a26099b566559621471d368ea285bd29d64182abd5271182f2b190551b921a11ac" ++
    "044b08eee79598a619ec54fe18fe9d3eb89dadca34c44e5e11a3c8cae70206365cf357eb4581dcabb5228189356ab599" ++
    "5ec9894f7c8c508f5f306a86d8eca93b0f553c31fad038b9eca5e9218e97b100113853d5861310adf7743bd5906c3d5a" ++
    "8a719fcdffc9291ba0690bf6da4cddd61e4d16b468d34e719660f42ada64cdc589f2663d441f4118b1350ad288fa2d7f" ++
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

/-- The same at digit sum `161`: the randomizer 124375. -/
def sum161Signature : Bytes := hex (
    "ffffffff000000000000000000000000000000000001e5d70a42964d6f9c4b0e3afa8947f167ba4e576e5adfe2181650" ++
    "d335e468b694c365fef8a8bdf9610bec48fce28c98759578fd627dce6d7dc709d7969863cb2a5480212489a7b870ea7a" ++
    "ad2d9697999d5258e7c62bd75daf9d82f06aa7427a4357e5de2ee93d0a47bd4fa244bad3bdc0def22b4fad4631ea40d1" ++
    "281dae854a3d961a998f43241ffe07834dd48ecbb8eae8ddc6060e629c8257c056f5d683fdc3932fed19ad0ff71e77ad" ++
    "03fa9f84e60528ca1d4d03aead144d003e984d15c5a8eb5c6e1a52cdde2c79aebd3ae07a6fad8e0c8339af5824d014a2" ++
    "89cb657a3b57125b793fd23847bd4e8938ffe59b046c9b0e016702de3c0d2fc4a2b5cd02cbf21207322fa751711aad42" ++
    "cda30d825f06516ea8d7fad6ef1734e96fd50b7b55678ab401c36634da2d339872959304fe729d2686aa562f77b2d38a" ++
    "41f3fb5828f70be69ff0ade339fb463f5a3d0bf7d1efd3f1d62873ee241a4d97b576316f5f977782212341a3b2a2e8d6" ++
    "416badf7cc372c292129feb2ee0e9e61aea2eb2edb98d551d6411a0a9e0dcbfac512b6319ba69d3956df9e21b93fe5b9" ++
    "6181c2ff5d1ba8f58550fcf4e25778d2d58bbc95d21318b7f3557db1b8cc738af96b360cd9ed7c6cd1ba102cef0a805a" ++
    "229330ece0e26088f45f6cde8f921f41750ef6e47badf9569b347c965fdc96b31059b94ed11de9e58db8dfaf5683f58c" ++
    "a41fd50619afe93b3d6d1f1d81e69919d3a0cf509c6fe4ec07c67108b6ebbc6747b69745b466f7da133a1e1b7c39f9a3" ++
    "bf3c5de9d2a6841a5a10b51d16542d47e3b197054a9ad54cad8092e3a10130e7fec574ae84d4db6b279bb0425faae653" ++
    "6c18b7b57cc04a09369f3383b32e91488764f995e050196a664e78275a76b473ce89d93cb59d0159d6ba3a90776a79f2" ++
    "d93b126a2f7f4dcd5ee7fc69782ad36e2dfcf4613600a0b279380e07ab98eca3733d695f7e0c0e579b059b6de22b5fbd" ++
    "94c7cd10a24211d50aa7b4a786b773fb3df1226ed76556c3e5745a2b6025123c7bed6ce58f8e3107caea892533775969" ++
    "b4d47dd72bbf496560e5cd6581091488966483ae0699e7254453751bb7bd8eadc778907e8950f4a4e1a7369ae61977b6" ++
    "c71b9c1cf2831246e0e41d67871fd11b54ae1c99b5fa31abc097cd3e314b033b838d9c358806076222138b38479186d6" ++
    "48619ad5511fe7304e26d16815460a9acf08168ecb5c96ad76737792329fd9c5c0d5e9168e359b921429275a2d9fb8e3" ++
    "7a5fd3ca76377d8b719a0c0e4ddff92e708151bf665bb59279958b8c6cd71d2003e35a9b3c94bc0f528e858b1af57f37" ++
    "d590b96834fdbac997f6d71801c8b9537c863c50091a6d665dabab54711a24211d013a1e81e371f0413621ed774aded0" ++
    "909e9e565c718822e6ce774962c0b9d1f5366102ce22a688f3955d318144257dab5e4a2c039d0db5a3c7fc607a395bc8" ++
    "e494640c12770236351cf304f9b02bcdad3362639b98b8230dd1d0440e9a975f6f347e5871cbfa47751f0d414f84cdef" ++
    "882942215bf22068e072dd5f2db68b2e309896c6d4c4b56dfaf26720604043999d31095a530d7ecbca6f6e4688328e69" ++
    "51ffea19b21a70cd20dcdaab8fc7a92e67665a294594d4cbb232b6e856aef9d9345013b02dd0bdf295cb71332438946b" ++
    "1d7ad8929e5da9074c9039d679599493fed7269215acf8fed8e2de67d44f42522bbb57332f9a683660cd72d4b8cde2f6" ++
    "f743710647448ceea21f04681d2cfc1cdf5187ae2f1d2a48eccc2ff8d6d0baa440b5f046f9392626fadffe15730bf611" ++
    "fb631ea10524d2d47ef5530ac697c16f450f31aa40093094d1dbb3c32d82d89f59b220d8be056cecdf181bc5df3d3758" ++
    "53d20132b7d1446f93a88735f143baf0dba99e321f94b10dec49b8710455f7aa94ed63c3fe386ebccf7d640bc512cad3" ++
    "edd4b8eb8b145228b2581083d3b439a26099b566559621471d368ea285bd29d6c0147bb0cb31f4215f4cb329a5e423c0" ++
    "86618ef78aea50f616402661dd633ed881b0045b4aa878dbdf39c2ac9f308ab6c61c1c41e06dda603d64a0d6fb27f712" ++
    "1db42f4a8ec59d6e10185726d197d0fdb14e24b6634b4e0b2347d37ad69f52435314167c60c4618d472bd6270663ec2a" ++
    "54b8b344cc614059552f2e7753a9f0f98c0b99a2339f0dbc61c5faf1da64cdc589f2663d441f4118b1350ad288fa2d7f" ++
    "ab4f64b2eda2388c5ed71f5ea7e1aab05cb01ea12d536a9911aba0a1e457ea26bf6e62413013073c05c29e861c9aa90c" ++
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

#guard (sum159Signature.drop 4).take N = be N 51648 ∧ (sum161Signature.drop 4).take N = be N 124375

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
of `rootBitPublicKey` sum to `T`, 337569, and the chains opened at those digits. -/
def rootBitSignature : Bytes := hex (
    "ffffffff00000000000000000000000000000000000526a1e2f281ea016fb9d802d3be8b2315bdcebaeede86994db450" ++
    "0e939684d72526a5784452c7395f4ea448fce28c98759578fd627dce6d7dc709d7969863859846b27e74e9cc7e5bb7a4" ++
    "9e7a752f8f17910938ac4389fe5257fe73620171cb3f9a704042c5e9ed382d60af0c07bf062a5580507078c8db7f6c2e" ++
    "970987440e8ab348e752206b55c01695344405698e4e6ec75fc8673757564278c80688829e7ca189931a3b109a61fb98" ++
    "a92221b08071c8bb55c9abba9b9f0edd0f85561993f510291513d16feecaf90d18dc4d0be6af1b588d8f33461c0f13ff" ++
    "847dfc4eef3ce9c9182f291a52e3102be3dad6a89ed52a28f9be7d8654a0c143f4f4689de7b9ed312b56038de566cbed" ++
    "c62b065319416173d93641b321cb938201f258e785f19cbbdbf2dfcd60f012eb52729187b57d849bd8a068b327bba12b" ++
    "aacf6c50ad96ec569ff0ade339fb463f5a3d0bf7d1efd3f1d62873ee36d462a1430229387b214eecdc11dfcf750f98c3" ++
    "70ee84833392a9d02b6e12a14a717510d5064782bd81e8b2321a79b2a03f8e3d112b82a8b16e126d56df9e21b93fe5b9" ++
    "6181c2ff5d1ba8f58550fcf4f628e5927f77dcca833c3ae820437a8477948a7ac2fb0e430235baa762258d3c5f73ab11" ++
    "7614a0983ec7ff200b9ced8a0cf6a47d89325f43e2236fa09b347c965fdc96b31059b94ed11de9e58db8dfaf629b2a55" ++
    "b1247862b11588b9a7bfdbd20901b6ad2fbae0bfa2cff4937654df74c21a8deb7e4adb35e24e81896ef2a61e2a0f5b21" ++
    "d67d7c8949f4facc5a10b51d16542d47e3b197054a9ad54cad8092e3840a5498f41692b04f8e8f735562a6ed039ecdd0" ++
    "17457fac2cfd4397eb443dc95f4392162b51d4e7e050196a664e78275a76b473ce89d93cb59d0159d6ba3a90776a79f2" ++
    "d93b126a2f7f4dcd5ee7fc697c29ca3d289c6a53591bf5bf9a847f8b6e6a5382ffba1c5ca99cf5ec809df958e33c2690" ++
    "fb77c982eefb9dbda7a101d7327c0ccb3e5c80351823e8b6e5745a2b6025123c7bed6ce58f8e3107caea8925b9bda771" ++
    "b2f8fa8eee86785b0d34dc9944fd6c4a966483ae0699e7254453751bb7bd8eadc778907e8950f4a4e1a7369ae61977b6" ++
    "c71b9c1cf2831246a8bf88fb4b0acdbb53b68db0c23684089f95c9b1314b033b838d9c358806076222138b38479186d6" ++
    "48619ad5511fe7304e26d16815460a9acf08168e927a51aceb7e590ebeee411e43c0af6e7f9f4ee85ffb805b585069a3" ++
    "988b7e87502a3c06f7fbf8944ddff92e708151bf665bb59279958b8c6cd71d20e0a63dabfd26976f555f38ace72a7470" ++
    "e305225a1a7bc66cc3eba81027b9253b8c1223415e41efbb5dabab54711a24211d013a1e81e371f0413621ed774aded0" ++
    "909e9e565c718822e6ce774962c0b9d1a84c9fbf19dbd379f97c613952ed9c57f460dd43039d0db5a3c7fc607a395bc8" ++
    "e494640c1277023624b3e476f0bba17d742f608a34922eac24369a452967c12b60c8f5a132a1d1a28940cbcb5eecbc46" ++
    "fecf1aba1a6179fe3cc1f28addaf25f7e75e6fa2d4c4b56dfaf26720604043999d31095a530d7ecb3c03af3239bc6174" ++
    "4aee7a303ea023633a5209078fc7a92e67665a294594d4cbb232b6e856aef9d90a6d510998dedeba143906c6e3529e7d" ++
    "27c9f36e1405dc2799b90139fca2cd8d6bdad446ab4385afd8e2de67d44f42522bbb57332f9a683660cd72d4f2cb3588" ++
    "1a9648a3b88a8930ca9e9a7da9c1263aa27f1d20e503052b219ecdf2e543203726c75eea86ae77b30d4b67f743467a28" ++
    "9206d0318b40d2a27ef5530ac697c16f450f31aa40093094d1dbb3c3dd9ae1df16be7c270613972bc51301641002f924" ++
    "aa2d361df8550d6c5684e799bc8d27b31963414444a2889fd64bc6150703093b4cedf516257b4280cf7d640bc512cad3" ++
    "edd4b8eb8b145228b25810834af04f77d3345a62334a6ebdcc11ac4615469ac7049e0c51f8c25a94f3a738afc7245ce5" ++
    "4a2406a5e79598a619ec54fe18fe9d3eb89dadca34c44e5edf39c2ac9f308ab6c61c1c41e06dda603d64a0d65aaa8ac4" ++
    "4f4be8faff05c3a568778c9589a8fe78e66abba1a6143b98511df5259c71a63b82e2e65960c4618d472bd6270663ec2a" ++
    "54b8b344cc614059d8254ed4008e2a35fe125250e30f4bb241c878313f41d494754b6e34519bec45c639f16d549b51e7" ++
    "08d26ea17d76e1fe4183e93f7918676b8d7f00ee2d536a9911aba0a1e457ea26bf6e62413013073c05c29e861c9aa90c" ++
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
  (rootBitSignature.drop 4).take N = be N 337569 ∧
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
address type `SURROGATE`. -/
def surrogates : List Bytes := run ((List.range (H - CACHED)).mapM fun k ↦ do
  pure ((← secrets lowP seed 1 (adrs SURROGATE 0 (CACHED + k) 1)).getD 0 []))

/-- The pruned key's nodes at index `0` of the levels 10 to 32: each the parent of the one below and
of its surrogate. -/
def lowNodes : List Bytes := run ((List.range (H - CACHED)).foldlM (fun nodes k ↦ do
  pure (nodes ++ [← treeNode lowP (CACHED + k + 1) 0 (nodes.getLastD [] ++ surrogates.getD k [])]))
  [level10])

/-- The pruned key as the secret key of `keygen seed 10`: level `10 + k` holds its nodes at `0` and
`1`, the top level the root. -/
def lowSecretKey : SecretKey :=
  ⟨seed, lowP, lowPrf, lowPublicKey.drop N, CACHED,
    (List.range (H - CACHED)).map (fun k ↦ [lowNodes.getD k [], surrogates.getD k []]) ++
      [[lowNodes.getD (H - CACHED) []]]⟩

-- The surrogates are those of `surrogate`, and the levels from `10` up those of `spine`, which
-- `keygen seed 10` stores above its node of level `10`.
#guard run ((List.range (H - CACHED)).mapM fun k ↦ surrogate lowP seed (CACHED + k)) = surrogates

#guard run (spine lowP seed CACHED level10 (H - CACHED)) = lowSecretKey.upper

-- The nodes reach the root, and the surrogates are the signature's path from level 10 up.
#guard lowNodes.length = H - CACHED + 1 ∧ lowNodes.getLastD [] = lowPublicKey.drop N

#guard (chunks (lowSignature.drop (4 + N + V * N)) N).drop CACHED = surrogates

/-- The base of the randomizer of `message` at `235`: the search starts from it. -/
def R0 : Bytes := hex "af3ac3ab6d0d350d502f220f925a039fb5ec1038"

#guard (run (keccak256 (lowPrf ++ lowP ++ FRAME ++ message ++ be 4 235))).take N = R0

-- The search of `sign`: 85 attempts, the randomizer `R0 + 84`.
#guard toNat ((lowSignature.drop 4).take N) = toNat R0 + 84

#guard run (randomizer lowP (lowPublicKey.drop N) 235 message (toNat R0) 84 0) = none

#guard (run (randomizer lowP (lowPublicKey.drop N) 235 message (toNat R0) ATTEMPTS 0)).map (·.1) =
  some ((lowSignature.drop 4).take N)

-- `sign` reproduces `xmss.py`'s signature: the one evaluation that rebuilds `2^10` one-time keys.
#guard run (sign lowSecretKey 235 message) = some lowSignature

-- The key signs at no leaf index from `2^10` on.
#guard run (sign lowSecretKey 1024 message) = none

/-! ### The keys of `b = 0, 1, 2`, and a signature of the last

The public keys of `xmss.py`'s `keygen_range(seed, 0, 2^b - 1)`, and its signature at the leaf index
`3` of `b = 2` of a message whose search stops after 3 attempts. The signer rebuilds the `2^b` one-time
keys below level `b < CACHED` and reads the surrogates of the levels from `b` up from the key. -/

#guard (run (keygen seed 0)).1 =
  hex "255db9e33e72e8089cb82d9296dda482e3f1b9f0871addc4c96f3ef8181d5d73ebcb99af86277dd3"

#guard (run (keygen seed 1)).1 =
  hex "4ab7f8a8d1618a9c21d8cb9e10e5c2bb57d271c258c2ba91516bda6bc9329884730ec3efd8810670"

/-- The key of `b = 2`. -/
def smallKey : Bytes × SecretKey := run (keygen seed 2)

def smallMessage : Bytes := hex "2122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f40414243440002c260"

def smallSignature : Bytes := hex (
    "0000000337d708c02927e6f2b8f0ccaee527486de5ccb67d705cd9c7fba6c6e8a6714c1ff26c827f3fe10dae9cc7e5a9" ++
    "0c86e8d1cc915af10d9f61192b565c54a8f2e560e6500227edec2eccc2fb6ff8f45377882e4a9df146d447aa3e5cf6f4" ++
    "af78e9077ddaa0bfbeb2153c3912f8e81112ed38b6bfa022ed9242a5ddd3ca539948f9204af5dc59933904b833bdb9a4" ++
    "f72ba3b6a53fafcb9dadf161ac0149ba885d43b890353887caf12915369078b667191f6fb832fcc2c002cbb678510141" ++
    "5c85b09f72b5c63dc71b3305840adc63e3c3c1d432026b527f3942439e9922b268eba88aa04eee8ac58a003bc211545e" ++
    "fddbbb442d117d381756d799077346090d4810d5a366fad014079ea7f7a8010939afddddde710590bc6a34fd3ab7b7a5" ++
    "c7ca892deeea5593f8b71705103180a750fc601e3750f263c9975a5443665b104d4c60c4fc40a694c31696ea5ae415dd" ++
    "13fb637f9525f35649c6a1afd8b6f0fb6f36d44305c6d4801a977b9d94354840ec47b3e881334ef4a0838aa0b246eaa8" ++
    "f07fed60f012ff415d1085ab6caeb2b3cd9124485fa43d332e19f2a6b6276fb4572b8f921571ea06f7d6a79f3944508f" ++
    "c088e22b04fa849a5836cfc3362bd74c7733c3e550fecbc6c587df1980ce33d0895815fc8f104ed2af3ac3dc45ca5618" ++
    "47623b297a11efd02b5de2b28dca2a46da0521344cdb9b3cf134673e3f61153aa591137b367cd2d42864982e2036e21a" ++
    "72df2715f77d548d439dfb81fc829773c3c62696816cb047616a47330540018c0a319d248c6f5a240fc6e05955a6abdf" ++
    "5795061e9d32567593b2b4853114ae23f79d83256767847df630728fe7ba20bde2c353531aaab271b1c0a0b75325b54a" ++
    "dea4614762ddd29bd90eb6f7da2b13f2c54d8786128982b058749f0cca3e69a52e2057fbc93f3e50909ec79edfea10ac" ++
    "97a4573a9a20f100ff1daa19595e232a9fea5e6a541ed93e1a815356d00e1586587bc0a37542d9118c5da39eeb525398" ++
    "8d3726bdeb0f790f0fa1fd40761d41a4ea25739096c041a9a018ccd3220707c6a058044891bd929c539b36714d148230" ++
    "8bfc65447161cb6a89a5f4f5bb490585ded5371a0eeb09c56a9b7f76fb5221be458659abf22507c02e68bc5672e496b2" ++
    "32101f1e1adcef3e442c50a0b2c7a3b1146569217b0e04408bb2b45b83cfdb5c93deb6899c04c73c0f541d692f0453e0" ++
    "0c7ec74f70381f30902a795dfd0ff338083c9771990256db7bd8ea4430f46d27fe0ec214d8dcee9cf262959e7c0812ed" ++
    "b53fd7be2bbb108a26bc0c63d6bf072e91d2f1d54de4d1d1fe18f9ebf44c92eb6de3997265a8b245025d1dc5fb168cbd" ++
    "a426881e024fb6781cdd4a293c9b983b1f6c5efe6a06fd14d9ad035f2c1159adec322eb635bc904e3773a33ed22cdf50" ++
    "8fe5488f74551bf5635767aa21bbcd274eacbed32eb27153463a26aac0bf5fc25733b86cac3979d734f58f6a78bf9f71" ++
    "175f6b85e83a7c8d431721533fd679d83c72d82bdba6b14d5a863034718198492495e99122008faa23ac3ee9cceed180" ++
    "9a9dbb3f333922de9b53b1918843b40ef76138c40a0289ed701c0a32c87cb218cdde7b365aecdc8cf81fd1101d5dbb80" ++
    "27b7542e921e4bf8ec01f893e4f3248526d3eb2e62b47547113153e325e11f3aa08d7e8164720f5ab7688b69200b0ae5" ++
    "6b42c287ace5ad20a9681ce5a85eda3df07cfd9584ff14c30f47e2df677a87dd50530fd1ff85875b31fbf5f2bc6f80c3" ++
    "036a37c9f3c95b0c22eeaad10a50bbb2ec6f5768db3b6d844638c76852669ab21de5ae2caa56d22da3e0834144fe6c67" ++
    "29befcf179d931ac304b2b58d7026073247701c2143f146ed2edc788c3922ce5519f56982c33200aef6975d4163f88e6" ++
    "a21bba5a49717b9a26c30d7ca4c390c2df421935551435e6a72e8c4897fdef5184952291b894b50abb90375de0890e5a" ++
    "59330f956673ec8315bbe202eb78e889c00a68985e88154980c4df0c61e005cc9d3d95ca7aadbf423a66e0c04365dd55" ++
    "9f4430c83c33e10bd232121a9a9ad7f6e95da43edd11983f9b6d856ed8b53d09348776b5d069a04681fad90f02a0d8f8" ++
    "f2852c40ee5269448315f8f1aa1179440f618fdd22026dfd0edfa6f6c7aae91e07212750aafe3cfc81339dde67c64177" ++
    "16feb029a9b3514cae37034f29d5861bfd6c912c5a737b97fef1d417e31ad75eec31c64bd10ca744fff6446bd38ed6cc" ++
    "ddf94dfb148a19fe7f93328923a9150a165da1ca440ba1cdbd530387f050c4b1a5edf6699f218d31a3df755d87994ed2" ++
    "15370b4453bed435da7247046b0e626120a38a45fbf66aae1b55625107287b7a3475558745e966bde45748c384547649" ++
    "2901073ab9686b6ffafd6444b5463421606f54b338ca6b398aeee4fe70a6a33d5678cf6260d17dbe25f81ae9e694091c" ++
    "949b9eeede5a778ba295d522154d218ff84387fcc748ef196b0859c14fa29e105f808b9cbfece0d41c8b9832530d2350" ++
    "4bc8dc07ad1c0fa16528ce165df8ce5ad0cd9210ee295ecd67c27c9062478e7e8cdedffb3b5fdc31e280bc9b29181ba6" ++
    "472bcf50732195b25889b67737ef71c921ee66caf1699d3867cf7327b985448611959213b6fea4cdfdf8a460d2e5aac9" ++
    "9136284108f6beb5016cc5e0dc2e8672f0fc4284efac46318cec778c7bf4ad7bc9e035cddf6dfbabd02fdb340f74092d" ++
    "58b87a91e09e93be57221606a112f9e7e5f6bf1aed5ee5980e2583b615a45fc2ea1ac9c119109044078b7041c4a0812e" ++
    "06faa9c3abfdb3ebd7cafa75a3bcef8e4286c930c26600661536f46f440ee2cdba22fa5b8489e702e73be4bba2033b15" ++
    "d4d8a76506fdf47322f428ccc2b326d4add9fa3a609ac270d3974b74d79c707a2bc2e54c3fa7bc3d4c05e6ff97bc194d" ++
    "abb2a9164ae5882f9c080c911dde7008671c722749069f08b2187fe952ae4344cb1cff611064e5a494c005f34ff68d06" ++
    "5cbc6c6c552512cfa0a618c98f714a85977c4964bfa6ac15a3ba6101ec271bcdf7eb5fb82d593526acf0cca5c06cd0cc" ++
    "cfc1d7d0de93d6ce462da82a7e36ecf85b63da82ab5f23f490c140728dfffd1639c94d19131c5a3ff79a2ecf9affafd0" ++
    "123423b9edb5b5e0d753a423bc04f1890d73c7f5a3ae573ff7adc06ca4b7488335a4c82104a70615e92dd1bc211b1b96" ++
    "861eda46dcacd92d")

#guard smallKey.1 = hex "4c1a7c5edb74460dfbabe25dc4b0c846959f05a0bc30d92237a971a89e6baeaa0cb07caaa0e1d23d"

#guard smallKey.2.prf = hex "b77b39fdea87cfd919e285a66df2560a097ca878f49caa9b4a5c13e8595acb3f" ∧ smallKey.2.b = 2 ∧ smallKey.2.upper.length = H - 2 + 1

#guard run (sign smallKey.2 3 smallMessage) = some smallSignature

#guard run (verify smallKey.1 smallMessage smallSignature)

#guard run (sign smallKey.2 4 smallMessage) = none

end Tests.Spec
