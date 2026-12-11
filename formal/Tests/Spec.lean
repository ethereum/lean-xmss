import Tests.Vectors
import Scheme.Spec

/-!
# The scheme on the vectors of `evm/xmss.py`

The scheme of `Scheme/Spec.lean`, run over Keccak-f[1600], on vectors of the Python signer
`evm/xmss.py`: the seed `80 81 … 9f` and the message `21 22 … 44`, whose search at the leaf index
`749` stops after 98 attempts (the fewest over the leaf indices `0..=1023`). `xmss.py` signs with
pruned keys (`keygen_range`), keys over a range of leaf indices whose `P` and randomizer's secret
bind the range and whose tree holds surrogate nodes outside it; the specification's verifier takes
them as any other key. The vectors: signatures of pruned keys over the leaf indices `0..=1023` and
`2^32 - 3..=2^32 - 1`, signatures that only the sum check or only the root comparison rejects, parts
of the specification's key generation, and a signature of `sign`.

`#guard` evaluates the interpreted code of the scheme: one Keccak-f[1600] call costs about 1.6 ms,
and the one evaluation of `sign` (`2^10` one-time keys rebuilt and 98 attempts, about 273,000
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

/-- The SHAKE256 call of a key over the leaf indices `first..=last`: its `P ‖ SK.prf`. The
specification's key is the one over every leaf index, `0..=2^32 - 1`. -/
def keys (first last : ℕ) : Perm Bytes :=
  shake256 (TAG ++ List.replicate 4 0 ++ be 4 first ++ be 4 last ++ adrs KEYS ++ seed) (N + 32)

/-- The verifier's steps without the length and sum checks: the digits' sum and the root reached. -/
def rootOfAnySum (pk : Bytes) (e : ℕ) (m sig : Bytes) : Perm (ℕ × Bytes) := do
  let P := pk.drop N
  let x ← digits P (pk.take N) e m (sig.take N)
  let values := chunks ((sig.drop N).take (V * N)) N
  let ends ← values.zipIdx.mapM fun (value, i) ↦ chain P e i value (x.getD i 0) (W - 1)
  let leaf ← th P (adrs WOTS_PK e) ends.flatten
  let top ← climb (treeNode P) leaf e (chunks (sig.drop (N + V * N)) N)
  pure (x.sum, top)

/-! ### A signature of the pruned key over the leaf indices `0..=1023`, at `749` -/

def lowPublicKey : Bytes := hex "0e61665e8237e574498b7d1612dcaaa81ca3b79e249b3f5c33cb7304617e77b817102e1ce1ee1322"

def lowSignature : Bytes := hex (
    "c3fe65f14f6a7d710e2956f2769b1ad00a1cd2adb7eb86b98aad3f66cb1f1c55210727a630e7a39f3bdbb254dde62c3d" ++
    "bb92870cb160279a5dfde4e8ab9f7ce2602eead49c240203525dee99d17adefc70d22558877ddd5bd2fedd5b523d846a" ++
    "54650ec441d29cff701d24e9d1227f6bf774bfb8257119f27b72e199f95fd7c1c6fffa7a22a2bdabdc149bc4a2990976" ++
    "0df8377e89282d3147b8ad91231efefe4fe80bdc78b508d63378ff4a40942a77ea4b12fef58b3540cb9b0c7d6602eb2a" ++
    "b940c0330f743a0dbcad1949fa16bb81832e20b912f58e62fe716aa6e106a737beeb2c73d94f2331e4198ea4968ddc32" ++
    "2ae56a55ac90a1d58274158514159961a0c0e3d755aac885e4284d968889444586de2cf6f597f5fa675f78bcf57cff9a" ++
    "569eda8232cbade1ee084eb00ab1933ee809004db7194bfb04745e76fd4c44f464c071df709b9cdd038ae9bc78016c6b" ++
    "357ad6af93f46050d623d49e44939797415c8b22fc036714d7f6535171d62d6f6032ffb914a28cf135d0f6d9c7742532" ++
    "30e43cadb54ec7fbf7ea5ce09965c11af6fb9f1a41c171d18b28835f87a8fab6e459c2c60cc64c79cdbf3424356ef773" ++
    "47a9bb956aa0dac98a73bcfe4ffbbb78d715e01327c99d41e3c05ba935b12f086d14b6b754494e1b708a006971661f6a" ++
    "50c40b040f2a47a46a1a38c4ead255e4c3690dafec7fa621d7c8dd4e5994af3bd3d9fa3c138afa06c3c342acfcdb8089" ++
    "3f47c333734e980a5cd2563e70c3cb1c7c4106d38da93732797d49d8b491b0f5b1d1cd0985d60df2268894d0221c2405" ++
    "10e4c9c5ad269513e33b6d532515d69c252ebacf287cdd98c83a066a32b7dfcbe8a025ca272fdf81620cc050f8488890" ++
    "b6a89145bef8097408daedee8b2ec2c8a7d9b08b6e70c6ee32574b41c601a7457c9b7feebe34aa1e032e510e0bce2f88" ++
    "83cde6208d63067b3552c12b077d7f83b47d02c0caa8ea68824a9f5bd187834efbd03f0c2512966c1fa5168a3bb9c413" ++
    "31cd3821d750794d82145ab2c544583d0941d8a3491bdfdec672640a995f38c1a0b74db9b98efeb16c61153acf7250a4" ++
    "c83990d044028eeb38919bd3fc255bb7291e73759f041d091f72658c27c52f2462e722589d8a70c38a2503de4dd608ba" ++
    "83304bcf454f18327b766299cf01dc3838b9816819a30959c3c5a2523d06e5a34b4e7d7be79ba30742c6b2bc0e6f36f0" ++
    "ba958ba53db4d54ac13b821a80a9cc5f99aace02e46578d193a9b8cadf0d27638c0e9cdf4b2d5fb1017a6d1049c92a47" ++
    "afdd7c7f13a03de7f7d43b184b0d4e12b41f34427bed39c7c1ff623fd9bd69f2d0d7ceda4f4a703c7c50343e27cb7484" ++
    "fce808cb7b65431ad7586c05168be0655db459c4dc4e698e8386e1cd1cf979999ed147ae9a890cb9dab16389fbbae14d" ++
    "f591ed488b038a2a736eb858b9dbb206da386f4204045d2d9dcbd1044b7e31a9ccf77ec7c67d40e32bfe4532acb180b2" ++
    "d1976878f4a887c6144f8fdf7f89fce518e0affa700c5c5f938a016e810605a3e5bbb06fa7da58fea68abd775cad48e3" ++
    "b54640f0e8f981324d12c122e23639558c38b2f85d7005cbd5581ac3ae2788c76ee8e5b3a7f56bf04ba41494c89f6ef2" ++
    "f09434089ba640f75dd1b1a8bba5866ff0cbed797070f830c19b07822947722551b6a8deade92cbb9de8154e5b94bcfe" ++
    "bf3b34b26a0798da80a5d157e8cdd58559f24f18bfcc35ee3191cd0da6950cd01d8ce7b4b6d9f71767fb7637c2befd4a" ++
    "b3a0f3a193149645dc67dbae733f9837d6d9efddad34c6ae42aee69bceb99ef2bf53af8a2016911bb62657a11ba36214" ++
    "0dc8567beb7e7b5122b02c228ec74c64afbef16c3f41e96e9da43653e3e9a9d44c8ac37041b2b79bf58727ebaa1a5a7b" ++
    "aa638d875e5ba349c29e213c07c6cc0b73a95846f69dbbebcbad4c9555089e6a812880ad37c947ad6a9bbb7f17fb4127" ++
    "31daf30b0482e207a59fa52fb9ac5e8c25d6de1ea223a7c605bcfe0ca5f752dbc084bc6947a48d9f2509d50e1201cb70" ++
    "d39bc92af11582198957df0e608ad3a241cf38cd62e59893fa49a980742578f5b282ce41393ad4a04a5f3abebc55c8a1" ++
    "8ccc603311dcdfee81cfc3db49828d8e43eea901e30be20d86119291d8f47e41ddcb2a982783a01852bb61ed62ff4ee0" ++
    "0369ff39fee7f29ce978a7fe34f54070cb73c95ef0877ab88c8782ca9a1740685950a21d8c62c3aad53ca41867d72251" ++
    "6f126c63d5ef8c50b1e7523f4a7d6158757955d7ca23af7588dd70cac2252fb166efda252018c6cf2bf34438e5250651" ++
    "e52c215b94254733c138baf66c9391d55c15978faa4b2947df5333257686e0b0ca1e50e87f7d071a8b2a7fa2aff109e5" ++
    "4f53d6e604c23dd1c308024382859dcdbbd5baa2caded4cc55d7738490f371c17bac3d3083edfe1baa355c0037de2ee5" ++
    "de73f663dabb4117c0c38b751b051167781c4f569e31b5a88d2119c53acd206e63880b0f8d56a30a2fa081b1fcdcdf5a" ++
    "2b640687779ab45a5cd2e33261ed14d044609dc06aa9bee7bec41370354d702f545f8d260ce953bc5e3129afb0a80b88" ++
    "53e6d63b87f8a024b90e946e8092c7a152a53d371b9aa1538740b2d008c9935df9f01c50aa22b18c6f22a45a62005d96" ++
    "3bf1661a36380eb4384ba16e0262077ae2713bb85a035f223c52e7206a109a9ebcdfc4635df955fa65e9c54c71c2e8a4" ++
    "934b6ced281f5d42b0b353ed470c0cac83072e4a65954fc40e46f46ce06d036e6330de1bf2e2e87fee90e7e9a97e337f" ++
    "f949fcc901e74f945a896edccfa8ebb0299c8c1ebd9ffca1dc6e4f4cc7cc9e0170ae0b1c55a9d7c9f1e4b8fb569e2d65" ++
    "f0e919b491ac8864212daf0dff44cd26020644a824c73b3aef71c3af4b26f02ea7159f01a5e6a6d66d1d55fa0e2d7e34" ++
    "ddeaab36d4fccc6ef5cfe5eb502d5a0dd257efc27a7b5ce249ab6597e67adab1f7a1c279943d9f516e6e0bfe0d9c50ab" ++
    "0cb3452d8c1ffb869bfb9fb2f62dfe9a04f8ac021af977290e1e4ad66f55ece43380df08ea0996dea128444dc2358316" ++
    "bce26f57ebab65f34d5377b7dc1c1d88ae52b1aad718200bf248f9dfa031efda48ae6229947166b4ff9ef412bf8eceae" ++
    "8813ac3af819762073c11e925d1cdf3e31748f27a8e511e1708c2e5839e37f8540bb7a7490983e5a31a130ec3841ccf8" ++
    "b96318d3")

def lowP : Bytes := lowPublicKey.drop N

/-- The pruned key's randomizer's secret. -/
def lowPrf : Bytes := hex "dea44d72c73a816bb5083bc19d6691181afdc11f53b8c887f837f8bd3bc70b37"

#guard SIG = 2260 ∧ lowSignature.length = SIG ∧ lowPublicKey.length = 2 * N

-- The pruned key's `P ‖ SK.prf` binds its range: the specification's SHAKE256 call with `1023` for `2^32 - 1`.
#guard run (keys 0 1023) = lowP ++ lowPrf

#guard run (verify lowPublicKey 749 message lowSignature)

-- Rejected: another message; one bit flipped in the randomizer, in a chain value, in the path.
#guard !run (verify lowPublicKey 749 message.reverse lowSignature)

#guard !run (verify lowPublicKey 749 message (lowSignature.modify 0 (· ^^^ 1)))

#guard !run (verify lowPublicKey 749 message (lowSignature.modify 96 (· ^^^ 0x80)))

#guard !run (verify lowPublicKey 749 message (lowSignature.modify (SIG - 1) (· ^^^ 1)))

-- Rejected: another leaf index (`748`, `749 + 2^31`, `2^32`, `2^32 + 749`).
#guard !run (verify lowPublicKey 748 message lowSignature)

#guard !run (verify lowPublicKey (749 + 2 ^ 31) message lowSignature)

#guard !run (verify lowPublicKey (2 ^ H) message lowSignature)

#guard !run (verify lowPublicKey (2 ^ H + 749) message lowSignature)

-- Rejected: one bit flipped in the key's root, in its parameter.
#guard !run (verify (lowPublicKey.modify 0 (· ^^^ 1)) 749 message lowSignature)

#guard !run (verify (lowPublicKey.modify N (· ^^^ 1)) 749 message lowSignature)

-- Rejected: a signature, a key or a message one byte short or long.
#guard !run (verify lowPublicKey 749 message lowSignature.dropLast)

#guard !run (verify lowPublicKey 749 message (lowSignature ++ [0]))

#guard !run (verify lowPublicKey.dropLast 749 message lowSignature)

#guard !run (verify (lowPublicKey ++ [0]) 749 message lowSignature)

#guard !run (verify lowPublicKey 749 message.dropLast lowSignature)

#guard !run (verify lowPublicKey 749 (message ++ [0]) lowSignature)

/-! ### A signature of the pruned key over the last three leaf indices, at `2^32 - 1` -/

def highPublicKey : Bytes := hex "51f2156e879d5ccadff172e9e3eada9d0b6e1d4d14bfbfbd68dd8b9c2a6a7742a8e607be430b8514"

def highSignature : Bytes := hex (
    "1b5a5e028002d95dd5dd58819a0930a615fc2eda53de79de5cb336ea5c12d98eb590c65dbe31c0a1994db4500e939684" ++
    "d72526a5784452c7395f4ea43ca704880ad5d1ce40a8c6b41866bfeddd78bb23859846b27e74e9cc7e5bb7a49e7a752f" ++
    "8f17910920fb4540d5dbdf85d597caaed80e91c588fce6b20a47bd4fa244bad3bdc0def22b4fad4631ea40d197098744" ++
    "0e8ab348e752206b55c01695344405698e4e6ec75fc8673757564278c80688829e7ca1895d5c002dce415d3831ed8d2d" ++
    "dacbcd3adf86478bc2a216b20ac308159824a8aa0bd413d52c50fac618dc4d0be6af1b588d8f33461c0f13ff847dfc4e" ++
    "e9340925e38502461088587d9fc50d3a88744a0c016702de3c0d2fc4a2b5cd02cbf21207322fa751b56f24e4476a3f13" ++
    "37220781d0d9980a7e91a3776fd50b7b55678ab401c36634da2d339872959304b57d849bd8a068b327bba12baacf6c50" ++
    "ad96ec560019eb8e7c01859840224991c9e889713b66fdb7ee10685cac57a63ebb307e9da6f41735697407664f5740c0" ++
    "4eb68079e34f643a7574838ed3785b22c0fed5a1ad7ae33549931f97a30359b62f00634c8ba226dcea32058a819135fb" ++
    "00acc465c73213f5e25778d2d58bbc95d21318b7f3557db1b8cc738a4eda81a18681d4c473ee464f7288206629bb0a7d" ++
    "17e2f2e4e743bb2ade061e67514b515e2e6f500d9b347c965fdc96b31059b94ed11de9e58db8dfaf629b2a55b1247862" ++
    "b11588b9a7bfdbd20901b6add3a0cf509c6fe4ec07c67108b6ebbc6747b697451bfb609107dce968317a88d1bd2306c4" ++
    "2156808f5d29d8d30785e67459d07b1ab4bf01706d393012840a5498f41692b04f8e8f735562a6ed039ecdd0cad2b60d" ++
    "f4af1473b0decaf8bc603d2d9bda41008aa6248e0a5f96d309e23b7d790ab984387d890fdd72fb00d72ae1cce78d1bb4" ++
    "91cd1ed0b6110238782ad36e2dfcf4613600a0b279380e07ab98eca3733d695f7e0c0e579b059b6de22b5fbd94c7cd10" ++
    "eefb9dbda7a101d7327c0ccb3e5c80351823e8b60fcc9a860d3e7fee8068aff2d8cb8f9c1626beb4660542dc263a6812" ++
    "878c70831e51f05c2c75b345d97af5f6b7a847464128333eebe17e443192d017de8debf1f308b0b6eba10507266ffb87" ++
    "7041f3c0e0e41d67871fd11b54ae1c99b5fa31abc097cd3e0044bd3926e4ed84605c6f871d8b560dd064b44d48619ad5" ++
    "511fe7304e26d16815460a9acf08168ecb5c96ad76737792329fd9c5c0d5e9168e359b92090d681b824679f0206a14b2" ++
    "a6493fcbe6369fc17cad6cb6522537dccec7ed00af01ad8007b3a6399dd9f452f3c112ba1c9b117508f0d59ce28b7274" ++
    "309a06d42d83709719e9273114f56c14050dcfa056d881129a5bac956bb21f40510c11e2f3f01b2f62297a9046942064" ++
    "7dc8476cca3d3813837fe30e9e33df6264f142a73e81fff9d3ae11fa8fa52d62ae8683551d625a164cb11b999368b62d" ++
    "3fa15690562b62bed05982779d02c9571ca5bbc613528c4d0e9a975f6f347e5871cbfa47751f0d414f84cdef4ffa8e46" ++
    "63f10292666db72b5d9a3592fd62c382579db2f46a70a6a487b6dab5a76d1fcb3166111f3c03af3239bc61744aee7a30" ++
    "3ea023633a520907c0e3e471f4183aff8a56529251f44d9bcf354cd830ae5cb48a45c014d4aab9c7b49a21248ae6cb2b" ++
    "0dbd6714a5ca409acb38a38e8441f56f1053eb5ad8e2de67d44f42522bbb57332f9a683660cd72d4f2cb35881a9648a3" ++
    "b88a8930ca9e9a7da9c1263a22a9cd1fd6199bd2366afea32ec2cfe3f86e0347f9392626fadffe15730bf611fb631ea1" ++
    "0524d2d4ca73237b4e454a352d00475468008e76aabc1b042d82d89f59b220d8be056cecdf181bc5df3d3758aa2d361d" ++
    "f8550d6c5684e799bc8d27b31963414444a2889fd64bc6150703093b4cedf516257b4280fcdf5b36977da86e3595f54b" ++
    "7d7a0bcf820f43416174e70d8616ad2851bf12682ab97842a5dc6a07049e0c51f8c25a94f3a738afc7245ce54a2406a5" ++
    "e79598a619ec54fe18fe9d3eb89dadca34c44e5edf39c2ac9f308ab6c61c1c41e06dda603d64a0d6356ab5995ec9894f" ++
    "7c8c508f5f306a86d8eca93bb14e24b6634b4e0b2347d37ad69f52435314167c921e82fd08db7919a4b202074f49e382" ++
    "ac15160b552f2e7753a9f0f98c0b99a2339f0dbc61c5faf1914623e2a37b06cc31252d5039a8fe3b481285a2ab4f64b2" ++
    "eda2388c5ed71f5ea7e1aab05cb01ea1184516cd7e700b4cbfacb71e17a3327fc618df7c05c29e861c9aa90c4633ca7d" ++
    "dae6a52ff28d9a95fd5397ea96cd014baab7b6843fd1510e69ce8d0c182bc80bd51ff3af901ff41e3735a9fc1261ae8b" ++
    "035d484ff5ddb0c70679c49690d7ad2639f60a43d64b1efe6f80130b80716e22cbf72ee5b49c329a2767abd6a5a208f4" ++
    "105a57363f579285bfc34939fe23e685ad69f3c55c053141f7d6cdec1b8d4ab94056c3ff70b851f502aa13d4f9d30c92" ++
    "fd0aa34e959e9ec2d06b478caaac7f34051b661897140ad35937b127f6a6459c0f759940175314354cfb07414c428a4b" ++
    "1c848f4ef58eabb0e6ba78712ae9caf1352d591b2cd86eaa46777ab4908a5a50253dda02b9c2e68460a08bc7c7f332a1" ++
    "349b2b099ca2ddfdd3e0af53917f3c95af518150120740e128c7c918049cdaa1efc51d92db41663b95ed76a2160584e8" ++
    "9bfe2e1ada40b0b8a78d6548925a286cfb2989fe5ca2911d9ada8f38834845c7bc72cd2e0feb9713a511288b19466f75" ++
    "b1b81399ac0a978653951d2568d652b1a2d83285d47127e46c115efa48ba3b706e36c4e5d451a3b82b45bd6f97b093e3" ++
    "2aa9c2cae53bf616ff58da4a59accc2927929519a2c13c6e4950401a293b068e6228bd9108a795a98b6654526da46e60" ++
    "d43ab75fddc0d864e6a97297bc32c868fdf164053291ebbf2b086e22123fcea8dfdad6a60937f64e75f91463b2a55614" ++
    "d94639b005dbfa7fd086d042d0941a626132379caf114e2c787f80318fa29d4b3a9faa624df1323e9ac2d5fa2ad3b8e8" ++
    "b1e4bc56f5f5daac86f85734ab284f15999908c5dbac002aadb157fd3a91d05aef33c7d808cbe41634f330d70d251aac" ++
    "3c965e0a62902e30652d0d3e972204f9089ee24786afd891f13ea737aa86924e684ede59fcfb3e8aafe0b263e9fc674f" ++
    "4ec00a8f")

def highP : Bytes := highPublicKey.drop N

#guard highSignature.length = SIG

#guard run (keys (2 ^ H - 3) (2 ^ H - 1)) = highP ++ hex "585f31250518bd5fcc29456cd7eb2cb9c0aab15e46739e1528564679549e07fe"

#guard run (verify highPublicKey (2 ^ H - 1) message highSignature)

#guard !run (verify highPublicKey 749 message lowSignature) ∧
  !run (verify lowPublicKey (2 ^ H - 1) message highSignature)

/-! ### Digit sums `T - 1` and `T + 1`: only the sum check rejects -/

/-- `highSignature` with the randomizer replaced by the first from zero whose digits sum to `159`,
17754, and the chains opened at those digits. -/
def sum159Signature : Bytes := hex (
    "000000000000000000000000000000000000455ad82177e057186384ef2deda8840fd4e2b3c692fb917ab66d4d49cf3b" ++
    "c852383c302042ecc16cf9ce3ca704880ad5d1ce40a8c6b41866bfeddd78bb230e78c205d916cfc9e2a48bac25d1aeef" ++
    "babbdb58708c9ad20232062bc0ca48c7d34d6d4bcf3dd7b30a47bd4fa244bad3bdc0def22b4fad4631ea40d1169e28f7" ++
    "7a94654a3b2a9a9d1e0bb96fa24ebf4e8e4e6ec75fc8673757564278c80688829e7ca189f096f7f0b55a101338ff5c5e" ++
    "3e3d386aa0da3feb9b9f0edd0f85561993f510291513d16feecaf90dbd3ae07a6fad8e0c8339af5824d014a289cb657a" ++
    "e9340925e38502461088587d9fc50d3a88744a0c94849e12c762fb0a70babf0e6150ea11144addb9b56f24e4476a3f13" ++
    "37220781d0d9980a7e91a3776d49f15496e22329ab179295e0ea2a25d04c2a03b57d849bd8a068b327bba12baacf6c50" ++
    "ad96ec569ff0ade339fb463f5a3d0bf7d1efd3f1d62873eeee10685cac57a63ebb307e9da6f41735697407664f5740c0" ++
    "4eb68079e34f643a7574838ed3785b22c0fed5a1ad7ae33549931f97a30359b62f00634c8ba226dcea32058a819135fb" ++
    "00acc465c73213f59bb8cb1f98969c26cae5a616aafeb029a99601f0c2fb0e430235baa762258d3c5f73ab117614a098" ++
    "e0e26088f45f6cde8f921f41750ef6e47badf956e1b33d6bf09ce59d39f3b9aae70708b29a95f5885683f58ca41fd506" ++
    "19afe93b3d6d1f1d81e69919c5973f17c0a586df62c13e064110fdcf64be7783b466f7da133a1e1b7c39f9a3bf3c5de9" ++
    "d2a6841a5a10b51d16542d47e3b197054a9ad54cad8092e3d73bb1cd07f3e0e874ec6e5d5c6f5d308005a343cad2b60d" ++
    "f4af1473b0decaf8bc603d2d9bda4100e050196a664e78275a76b473ce89d93cb59d0159dd72fb00d72ae1cce78d1bb4" ++
    "91cd1ed0b6110238601bb433fd8d9609be1a8c8b719f3f059a500339733d695f7e0c0e579b059b6de22b5fbd94c7cd10" ++
    "eefb9dbda7a101d7327c0ccb3e5c80351823e8b60fcc9a860d3e7fee8068aff2d8cb8f9c1626beb4b9bda771b2f8fa8e" ++
    "ee86785b0d34dc9944fd6c4ad97af5f6b7a847464128333eebe17e443192d017de8debf1f308b0b6eba10507266ffb87" ++
    "7041f3c0e0e41d67871fd11b54ae1c99b5fa31abc097cd3e898d15b123af883873d742801b4f201fa8de4d3604e02ecd" ++
    "ed6803ddf621bdab6451c123052d086c915499df79949296a76ec0eb86940e3207929c6007cf3ed9cade6bf141f69fe9" ++
    "78a017b71c0106ea4ddff92e708151bf665bb59279958b8c6cd71d20e0a63dabfd26976f555f38ace72a7470e305225a" ++
    "1a7bc66cc3eba81027b9253b8c1223415e41efbb83f77fab398fcf3dd6f499449ddf30efb5dfc769774aded0909e9e56" ++
    "5c718822e6ce774962c0b9d1a84c9fbf19dbd379f97c613952ed9c57f460dd439caa40abb7ae32e462ae47bc01f63974" ++
    "21542ce824b3e476f0bba17d742f608a34922eac24369a454949d6d9fde0e754d2ee7b359f9d5b57e8f158d988294221" ++
    "5bf22068e072dd5f2db68b2e309896c6579db2f46a70a6a487b6dab5a76d1fcb3166111fca6f6e4688328e6951ffea19" ++
    "b21a70cd20dcdaab45e707066235f91f7c46879c810e81b79dcd0223345013b02dd0bdf295cb71332438946b1d7ad892" ++
    "0dbd6714a5ca409acb38a38e8441f56f1053eb5ad8e2de67d44f42522bbb57332f9a683660cd72d4d4eda08f91f08f17" ++
    "047d0a8402ecbb0f3d69d811df5187ae2f1d2a48eccc2ff8d6d0baa440b5f046ae535b6b1b6a0584efc3ec4014fa9b3f" ++
    "526bcecaca73237b4e454a352d00475468008e76aabc1b046f3a01abf2804ed9d71c47853be3b7ca5eb20444aa2d361d" ++
    "f8550d6c5684e799bc8d27b3196341447dcec6480051161e4940aae1e9711113aae9572b9261074b20be4f0fbd659ba6" ++
    "1c38e1ecf5f3a4b0d3b439a26099b566559621471d368ea285bd29d6049e0c51f8c25a94f3a738afc7245ce54a2406a5" ++
    "8aea50f616402661dd633ed881b0045b4aa878db11a3c8cae70206365cf357eb4581dcabb522818997fcb819f2d84c3a" ++
    "f8c5d50825a4cd74a751db55e66abba1a6143b98511df5259c71a63b82e2e65960c4618d472bd6270663ec2a54b8b344" ++
    "cc614059a0690bf6da4cddd61e4d16b468d34e719660f42a3f41d494754b6e34519bec45c639f16d549b51e7cf8be751" ++
    "d7f725ecaa4316793395e638fcad3b9c2d536a9911aba0a1e457ea26bf6e62413013073c05c29e861c9aa90c4633ca7d" ++
    "dae6a52ff28d9a95fd5397ea96cd014baab7b6843fd1510e69ce8d0c182bc80bd51ff3af901ff41e3735a9fc1261ae8b" ++
    "035d484ff5ddb0c70679c49690d7ad2639f60a43d64b1efe6f80130b80716e22cbf72ee5b49c329a2767abd6a5a208f4" ++
    "105a57363f579285bfc34939fe23e685ad69f3c55c053141f7d6cdec1b8d4ab94056c3ff70b851f502aa13d4f9d30c92" ++
    "fd0aa34e959e9ec2d06b478caaac7f34051b661897140ad35937b127f6a6459c0f759940175314354cfb07414c428a4b" ++
    "1c848f4ef58eabb0e6ba78712ae9caf1352d591b2cd86eaa46777ab4908a5a50253dda02b9c2e68460a08bc7c7f332a1" ++
    "349b2b099ca2ddfdd3e0af53917f3c95af518150120740e128c7c918049cdaa1efc51d92db41663b95ed76a2160584e8" ++
    "9bfe2e1ada40b0b8a78d6548925a286cfb2989fe5ca2911d9ada8f38834845c7bc72cd2e0feb9713a511288b19466f75" ++
    "b1b81399ac0a978653951d2568d652b1a2d83285d47127e46c115efa48ba3b706e36c4e5d451a3b82b45bd6f97b093e3" ++
    "2aa9c2cae53bf616ff58da4a59accc2927929519a2c13c6e4950401a293b068e6228bd9108a795a98b6654526da46e60" ++
    "d43ab75fddc0d864e6a97297bc32c868fdf164053291ebbf2b086e22123fcea8dfdad6a60937f64e75f91463b2a55614" ++
    "d94639b005dbfa7fd086d042d0941a626132379caf114e2c787f80318fa29d4b3a9faa624df1323e9ac2d5fa2ad3b8e8" ++
    "b1e4bc56f5f5daac86f85734ab284f15999908c5dbac002aadb157fd3a91d05aef33c7d808cbe41634f330d70d251aac" ++
    "3c965e0a62902e30652d0d3e972204f9089ee24786afd891f13ea737aa86924e684ede59fcfb3e8aafe0b263e9fc674f" ++
    "4ec00a8f")

/-- The same at digit sum `161`: the randomizer 116126. -/
def sum161Signature : Bytes := hex (
    "000000000000000000000000000000000001c59e53de79de5cb336ea5c12d98eb590c65dbe31c0a152050bcfa982ca43" ++
    "8134204d5f59b13b10fe2a1348fce28c98759578fd627dce6d7dc709d7969863859846b27e74e9cc7e5bb7a49e7a752f" ++
    "8f179109e7c62bd75daf9d82f06aa7427a4357e5de2ee93d0a47bd4fa244bad3bdc0def22b4fad4631ea40d1169e28f7" ++
    "7a94654a3b2a9a9d1e0bb96fa24ebf4e36239a573894a6f7bb9c9f0e4f739032d184d5b35d5c002dce415d3831ed8d2d" ++
    "dacbcd3adf86478b1a4a2742d45fbd5c46dc3bb8cdfb716a7fb0b8920823a6bf52adc8e9b9c34890b869744860bf19e3" ++
    "ef3ce9c9182f291a52e3102be3dad6a89ed52a28016702de3c0d2fc4a2b5cd02cbf21207322fa751711aad42cda30d82" ++
    "5f06516ea8d7fad6ef1734e97bc702376d28f0e7f1e8ebe3bf6257d9ff826c880f2e50868afcd9f97848281d990c76f2" ++
    "41c539239f0a44d23bc40c3c3b14f317398bfb7607c3c30f241a4d97b576316f5f977782212341a3b2a2e8d64f5740c0" ++
    "4eb68079e34f643a7574838ed3785b220de2bf3427324553804dcff8380c019c1a35ea9356df9e21b93fe5b96181c2ff" ++
    "5d1ba8f58550fcf49bb8cb1f98969c26cae5a616aafeb029a99601f04eda81a18681d4c473ee464f7288206629bb0a7d" ++
    "eb6db20e74232610d74e80eb4bcbc229b17d76f1e1b33d6bf09ce59d39f3b9aae70708b29a95f588629b2a55b1247862" ++
    "b11588b9a7bfdbd20901b6adc5973f17c0a586df62c13e064110fdcf64be7783b466f7da133a1e1b7c39f9a3bf3c5de9" ++
    "d2a6841a5a10b51d16542d47e3b197054a9ad54cad8092e3a10130e7fec574ae84d4db6b279bb0425faae6536c18b7b5" ++
    "7cc04a09369f3383b32e91488764f9958aa6248e0a5f96d309e23b7d790ab984387d890fd6ba3a90776a79f2d93b126a" ++
    "2f7f4dcd5ee7fc697c29ca3d289c6a53591bf5bf9a847f8b6e6a5382733d695f7e0c0e579b059b6de22b5fbd94c7cd10" ++
    "a24211d50aa7b4a786b773fb3df1226ed76556c398999de23d3a65918cec2697283f3893edf569dc660542dc263a6812" ++
    "878c70831e51f05c2c75b345966483ae0699e7254453751bb7bd8eadc778907ede8debf1f308b0b6eba10507266ffb87" ++
    "7041f3c0cd7093af33f79f334fb602579c7147e09ded2c26314b033b838d9c358806076222138b38479186d604e02ecd" ++
    "ed6803ddf621bdab6451c123052d086ccb5c96ad76737792329fd9c5c0d5e9168e359b9207cf3ed9cade6bf141f69fe9" ++
    "78a017b71c0106ea4ddff92e708151bf665bb59279958b8c6cd71d2003e35a9b3c94bc0f528e858b1af57f37d590b968" ++
    "309a06d42d83709719e9273114f56c14050dcfa083f77fab398fcf3dd6f499449ddf30efb5dfc76962297a9046942064" ++
    "7dc8476cca3d3813837fe30e9e33df6264f142a73e81fff9d3ae11fa8fa52d62ae8683551d625a164cb11b999368b62d" ++
    "3fa15690562b62bed05982779d02c9571ca5bbc613528c4d0e9a975f6f347e5871cbfa47751f0d414f84cdef268c0120" ++
    "3d9651c9ad0fab71a4c648ab23549c298ad311c148dfaf1fad1974f8f57ce7e23a5073623c03af3239bc61744aee7a30" ++
    "3ea023633a520907c0e3e471f4183aff8a56529251f44d9bcf354cd80a6d510998dedeba143906c6e3529e7d27c9f36e" ++
    "0dbd6714a5ca409acb38a38e8441f56f1053eb5a9359df01955efe11cb2f86a34c61970a72472c97b8cde2f6f7437106" ++
    "47448ceea21f04681d2cfc1ccf11ba6154eca9f849bace16e9fc5f84e5f1d10eae535b6b1b6a0584efc3ec4014fa9b3f" ++
    "526bcecaefb7444b746e90999799c2e33703c8560fde91a86f3a01abf2804ed9d71c47853be3b7ca5eb20444aa2d361d" ++
    "f8550d6c5684e799bc8d27b3196341447dcec6480051161e4940aae1e9711113aae9572bfcdf5b36977da86e3595f54b" ++
    "7d7a0bcf820f4341bbeb04f6ed61888229c581c353e8d85e6032a7f1049e0c51f8c25a94f3a738afc7245ce54a2406a5" ++
    "8aea50f616402661dd633ed881b0045b4aa878dbdf39c2ac9f308ab6c61c1c41e06dda603d64a0d65aaa8ac44f4be8fa" ++
    "ff05c3a568778c9589a8fe780f553c31fad038b9eca5e9218e97b100113853d5921e82fd08db7919a4b202074f49e382" ++
    "ac15160ba0690bf6da4cddd61e4d16b468d34e719660f42a3f41d494754b6e34519bec45c639f16d549b51e708d26ea1" ++
    "7d76e1fe4183e93f7918676b8d7f00ee184516cd7e700b4cbfacb71e17a3327fc618df7c05c29e861c9aa90c4633ca7d" ++
    "dae6a52ff28d9a95fd5397ea96cd014baab7b6843fd1510e69ce8d0c182bc80bd51ff3af901ff41e3735a9fc1261ae8b" ++
    "035d484ff5ddb0c70679c49690d7ad2639f60a43d64b1efe6f80130b80716e22cbf72ee5b49c329a2767abd6a5a208f4" ++
    "105a57363f579285bfc34939fe23e685ad69f3c55c053141f7d6cdec1b8d4ab94056c3ff70b851f502aa13d4f9d30c92" ++
    "fd0aa34e959e9ec2d06b478caaac7f34051b661897140ad35937b127f6a6459c0f759940175314354cfb07414c428a4b" ++
    "1c848f4ef58eabb0e6ba78712ae9caf1352d591b2cd86eaa46777ab4908a5a50253dda02b9c2e68460a08bc7c7f332a1" ++
    "349b2b099ca2ddfdd3e0af53917f3c95af518150120740e128c7c918049cdaa1efc51d92db41663b95ed76a2160584e8" ++
    "9bfe2e1ada40b0b8a78d6548925a286cfb2989fe5ca2911d9ada8f38834845c7bc72cd2e0feb9713a511288b19466f75" ++
    "b1b81399ac0a978653951d2568d652b1a2d83285d47127e46c115efa48ba3b706e36c4e5d451a3b82b45bd6f97b093e3" ++
    "2aa9c2cae53bf616ff58da4a59accc2927929519a2c13c6e4950401a293b068e6228bd9108a795a98b6654526da46e60" ++
    "d43ab75fddc0d864e6a97297bc32c868fdf164053291ebbf2b086e22123fcea8dfdad6a60937f64e75f91463b2a55614" ++
    "d94639b005dbfa7fd086d042d0941a626132379caf114e2c787f80318fa29d4b3a9faa624df1323e9ac2d5fa2ad3b8e8" ++
    "b1e4bc56f5f5daac86f85734ab284f15999908c5dbac002aadb157fd3a91d05aef33c7d808cbe41634f330d70d251aac" ++
    "3c965e0a62902e30652d0d3e972204f9089ee24786afd891f13ea737aa86924e684ede59fcfb3e8aafe0b263e9fc674f" ++
    "4ec00a8f")

/-- The chain values of the one-time key at `2^32 - 1` of the high key opened at the digits of
`message` under the root `root` and the randomizer `R`. -/
def opened (root R : Bytes) : Perm Bytes := do
  let e := 2 ^ H - 1
  let x ← digits highP root e message R
  let starts ← wotsSecrets highP seed e
  let values ← starts.zipIdx.mapM fun (start, i) ↦ chain highP e i start 0 (x.getD i 0)
  pure values.flatten

#guard sum159Signature.take N = be N 17754 ∧ sum161Signature.take N = be N 116126

#guard [sum159Signature, sum161Signature].all fun sig ↦
  sig.length = SIG ∧
    sig.drop (N + V * N) = highSignature.drop (N + V * N) ∧
    run (opened (highPublicKey.take N) (sig.take N)) = (sig.drop N).take (V * N)

-- The verifier rejects them, and the root they reach is the key's.
#guard !run (verify highPublicKey (2 ^ H - 1) message sum159Signature)

#guard run (rootOfAnySum highPublicKey (2 ^ H - 1) message sum159Signature) = (T - 1, highPublicKey.take N)

#guard !run (verify highPublicKey (2 ^ H - 1) message sum161Signature)

#guard run (rootOfAnySum highPublicKey (2 ^ H - 1) message sum161Signature) = (T + 1, highPublicKey.take N)

/-! ### A root one bit away: only the root comparison rejects -/

/-- `highPublicKey` with the last bit of its root flipped. -/
def rootBitPublicKey : Bytes := hex "51f2156e879d5ccadff172e9e3eada9d0b6e1d4c14bfbfbd68dd8b9c2a6a7742a8e607be430b8514"

/-- `highSignature` with the randomizer replaced by the first from zero whose digits under the root
of `rootBitPublicKey` sum to `T`, 18086, and the chains opened at those digits. -/
def rootBitSignature : Bytes := hex (
    "00000000000000000000000000000000000046a653de79de5cb336ea5c12d98eb590c65dbe31c0a1994db4500e939684" ++
    "d72526a5784452c7395f4ea4d4dc6098b1bed09a8e8486851c64b85d55b562a7cb2a5480212489a7b870ea7aad2d9697" ++
    "999d525820fb4540d5dbdf85d597caaed80e91c588fce6b207ae4c1949fb4245763e020ce5730efbb92c0830281dae85" ++
    "4a3d961a998f43241ffe07834dd48ecb36239a573894a6f7bb9c9f0e4f739032d184d5b3931a3b109a61fb98a92221b0" ++
    "8071c8bb55c9abba1a4a2742d45fbd5c46dc3bb8cdfb716a7fb0b892bd3ae07a6fad8e0c8339af5824d014a289cb657a" ++
    "3b57125b793fd23847bd4e8938ffe59b046c9b0e94849e12c762fb0a70babf0e6150ea11144addb9711aad42cda30d82" ++
    "5f06516ea8d7fad6ef1734e97bc702376d28f0e7f1e8ebe3bf6257d9ff826c88b57d849bd8a068b327bba12baacf6c50" ++
    "ad96ec569ff0ade339fb463f5a3d0bf7d1efd3f1d62873ee4e77a8d53793d01e8b825427aed1221eb864189270ee8483" ++
    "3392a9d02b6e12a14a717510d5064782bd81e8b2321a79b2a03f8e3d112b82a8b16e126dd5cf13ac5089686bdb41d020" ++
    "341c634ea5b2f1df9bb8cb1f98969c26cae5a616aafeb029a99601f0cdd0b271135ff6d82b111faf7d7fa5b6bd3ab707" ++
    "eb6db20e74232610d74e80eb4bcbc229b17d76f1d7971924862f61e23599139e36051377d5ff9c6c629b2a55b1247862" ++
    "b11588b9a7bfdbd20901b6ad2fbae0bfa2cff4937654df74c21a8deb7e4adb351bfb609107dce968317a88d1bd2306c4" ++
    "2156808f5a10b51d16542d47e3b197054a9ad54cad8092e3d73bb1cd07f3e0e874ec6e5d5c6f5d308005a3436c18b7b5" ++
    "7cc04a09369f3383b32e91488764f995e050196a664e78275a76b473ce89d93cb59d0159dd72fb00d72ae1cce78d1bb4" ++
    "91cd1ed0b611023838854a20f129f3af44422bcdaed3495d8d68c658733d695f7e0c0e579b059b6de22b5fbd94c7cd10" ++
    "80c849efcf81669643c3624e929676e65762f3e5e5745a2b6025123c7bed6ce58f8e3107caea8925b9bda771b2f8fa8e" ++
    "ee86785b0d34dc9944fd6c4a966483ae0699e7254453751bb7bd8eadc778907e402fa8938828f5ceeebe94f981515feb" ++
    "56465698e0e41d67871fd11b54ae1c99b5fa31abc097cd3e314b033b838d9c358806076222138b38479186d648619ad5" ++
    "511fe7304e26d16815460a9acf08168ecb5c96ad76737792329fd9c5c0d5e9168e359b9207cf3ed9cade6bf141f69fe9" ++
    "78a017b71c0106ea7cad6cb6522537dccec7ed00af01ad8007b3a639e0a63dabfd26976f555f38ace72a7470e305225a" ++
    "1a7bc66cc3eba81027b9253b8c1223415e41efbb5dabab54711a24211d013a1e81e371f0413621ed774aded0909e9e56" ++
    "5c718822e6ce774962c0b9d18f645937566775fd846db0ec849eb82db1d17f99039d0db5a3c7fc607a395bc8e494640c" ++
    "12770236d7c42c31ae09428a5de0d59d873b290cf6b0ff1c0e9a975f6f347e5871cbfa47751f0d414f84cdeffecf1aba" ++
    "1a6179fe3cc1f28addaf25f7e75e6fa2d4c4b56dfaf26720604043999d31095a530d7ecb3c03af3239bc61744aee7a30" ++
    "3ea023633a52090770c57a6bb075f5c167b7abf0b124a75cde1c80f4345013b02dd0bdf295cb71332438946b1d7ad892" ++
    "9cd31bdd046d08bd6b698505aaad842db4e06bfc9359df01955efe11cb2f86a34c61970a72472c97b8cde2f6f7437106" ++
    "47448ceea21f04681d2cfc1ccf11ba6154eca9f849bace16e9fc5f84e5f1d10e86ae77b30d4b67f743467a289206d031" ++
    "8b40d2a27ef5530ac697c16f450f31aa40093094d1dbb3c32d82d89f59b220d8be056cecdf181bc5df3d375853d20132" ++
    "b7d1446f93a88735f143baf0dba99e3244a2889fd64bc6150703093b4cedf516257b42809261074b20be4f0fbd659ba6" ++
    "1c38e1ecf5f3a4b0d3b439a26099b566559621471d368ea285bd29d63c23807eece195d39c006cfdb417180487c9101c" ++
    "208f6b20387db1e377828868a99d30a9346bedb8c7c2de599ab1c4b2e9caa3eee3f12383d1dbf676fb27f7121db42f4a" ++
    "8ec59d6e10185726d197d0fd0f553c31fad038b9eca5e9218e97b100113853d5173d5fa5bfb5849dcf030ffe02cd8461" ++
    "12a72dc9a0690bf6da4cddd61e4d16b468d34e719660f42ada64cdc589f2663d441f4118b1350ad288fa2d7f08d26ea1" ++
    "7d76e1fe4183e93f7918676b8d7f00ee184516cd7e700b4cbfacb71e17a3327fc618df7c05c29e861c9aa90c4633ca7d" ++
    "dae6a52ff28d9a95fd5397ea96cd014baab7b6843fd1510e69ce8d0c182bc80bd51ff3af901ff41e3735a9fc1261ae8b" ++
    "035d484ff5ddb0c70679c49690d7ad2639f60a43d64b1efe6f80130b80716e22cbf72ee5b49c329a2767abd6a5a208f4" ++
    "105a57363f579285bfc34939fe23e685ad69f3c55c053141f7d6cdec1b8d4ab94056c3ff70b851f502aa13d4f9d30c92" ++
    "fd0aa34e959e9ec2d06b478caaac7f34051b661897140ad35937b127f6a6459c0f759940175314354cfb07414c428a4b" ++
    "1c848f4ef58eabb0e6ba78712ae9caf1352d591b2cd86eaa46777ab4908a5a50253dda02b9c2e68460a08bc7c7f332a1" ++
    "349b2b099ca2ddfdd3e0af53917f3c95af518150120740e128c7c918049cdaa1efc51d92db41663b95ed76a2160584e8" ++
    "9bfe2e1ada40b0b8a78d6548925a286cfb2989fe5ca2911d9ada8f38834845c7bc72cd2e0feb9713a511288b19466f75" ++
    "b1b81399ac0a978653951d2568d652b1a2d83285d47127e46c115efa48ba3b706e36c4e5d451a3b82b45bd6f97b093e3" ++
    "2aa9c2cae53bf616ff58da4a59accc2927929519a2c13c6e4950401a293b068e6228bd9108a795a98b6654526da46e60" ++
    "d43ab75fddc0d864e6a97297bc32c868fdf164053291ebbf2b086e22123fcea8dfdad6a60937f64e75f91463b2a55614" ++
    "d94639b005dbfa7fd086d042d0941a626132379caf114e2c787f80318fa29d4b3a9faa624df1323e9ac2d5fa2ad3b8e8" ++
    "b1e4bc56f5f5daac86f85734ab284f15999908c5dbac002aadb157fd3a91d05aef33c7d808cbe41634f330d70d251aac" ++
    "3c965e0a62902e30652d0d3e972204f9089ee24786afd891f13ea737aa86924e684ede59fcfb3e8aafe0b263e9fc674f" ++
    "4ec00a8f")

#guard rootBitPublicKey = highPublicKey.modify (N - 1) (· ^^^ 1)

#guard rootBitSignature.length = SIG ∧ rootBitSignature.take N = be N 18086 ∧
  rootBitSignature.drop (N + V * N) = highSignature.drop (N + V * N) ∧
  run (opened (rootBitPublicKey.take N) (rootBitSignature.take N)) =
    (rootBitSignature.drop N).take (V * N)

-- The verifier rejects it under that key: the digits sum to `T`, and the root reached is one bit away.
#guard !run (verify rootBitPublicKey (2 ^ H - 1) message rootBitSignature)

#guard run (rootOfAnySum rootBitPublicKey (2 ^ H - 1) message rootBitSignature) = (T, highPublicKey.take N)

-- The root is hashed into the digits: under that key, `highSignature`'s digits no longer sum to `T`.
#guard (run (rootOfAnySum rootBitPublicKey (2 ^ H - 1) message highSignature)).1 ≠ T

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
  ⟨seed, lowP, lowPrf, lowPublicKey.take N,
    (List.range (H - CACHED)).map (fun k ↦ [lowNodes.getD k [], surrogates.getD k []]) ++
      [[lowNodes.getD (H - CACHED) []]]⟩

-- The nodes reach the root, and the surrogates are the signature's path from level 10 up.
#guard lowNodes.length = H - CACHED + 1 ∧ lowNodes.getLastD [] = lowPublicKey.take N

#guard (chunks (lowSignature.drop (N + V * N)) N).drop CACHED = surrogates

/-- The base of the randomizer of `message` at `749`: the search starts from it. -/
def R0 : Bytes := hex "c3fe65f14f6a7d710e2956f2769b1ad00a1cd24c"

#guard (run (keccak256 (lowPrf ++ lowP ++ FRAME ++ message ++ be 4 749))).take N = R0

-- The search of `sign`: 98 attempts, the randomizer `R0 + 97`.
#guard toNat (lowSignature.take N) = toNat R0 + 97

#guard run (randomizer lowP (lowPublicKey.take N) 749 message (toNat R0) 97 0) = none

#guard (run (randomizer lowP (lowPublicKey.take N) 749 message (toNat R0) ATTEMPTS 0)).map (·.1) =
  some (lowSignature.take N)

-- `sign` reproduces `xmss.py`'s signature: the one evaluation that rebuilds `2^10` one-time keys.
#guard run (sign lowSecretKey 749 message) = some lowSignature

end Tests.Spec
