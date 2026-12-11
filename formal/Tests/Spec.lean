import Tests.Vectors
import Scheme.Spec

/-!
# The scheme on the vectors of `evm/xmss.py`

The scheme of `Scheme/Spec.lean`, run over Keccak-f[1600], on vectors of the Python signer
`evm/xmss.py`: the seed `80 81 … 9f` and the message `21 22 … 48`, whose search at the leaf index
`658` stops after 7 attempts (the fewest over the leaf indices `0..=1023`). `xmss.py` signs with
pruned keys (`keygen_range`), keys over a range of leaf indices whose `P` and randomizer's secret
bind the range and whose tree holds surrogate nodes outside it; the specification's verifier takes
them as any other key. The vectors: signatures of pruned keys over the leaf indices `0..=1023` and
`2^32 - 3..=2^32 - 1`, signatures that only the sum check or only the root comparison rejects, parts
of the specification's key generation, and a signature of `sign`.

`#guard` evaluates the interpreted code of the scheme: one Keccak-f[1600] call costs about 1.6 ms,
and the one evaluation of `sign` (`2^10` one-time keys rebuilt and 7 attempts, about 273,000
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
def rootOfAnySum (pk : Bytes) (e : ℕ) (m sig : Bytes) : Perm (ℕ × Bytes) := do
  let P := pk.drop N
  let x ← digits P (pk.take N) e m (sig.take N)
  let values := chunks ((sig.drop N).take (V * N)) N
  let ends ← values.zipIdx.mapM fun (value, i) ↦ chain P e i value (x.getD i 0) (W - 1)
  let leaf ← th P (adrs WOTS_PK e) ends.flatten
  let top ← climb (treeNode P) leaf e (chunks (sig.drop (N + V * N)) N)
  pure (x.sum, top)

/-! ### A signature of the pruned key over the leaf indices `0..=1023`, at `658` -/

def lowPublicKey : Bytes := hex "0e61665e8237e574498b7d1612dcaaa81ca3b79e249b3f5c33cb7304617e77b817102e1ce1ee1322"

def lowSignature : Bytes := hex (
    "aa89439842c0e6c0f8294bfab12045d2c1d16f7520eb5f4b2b8cb1acfec66f79b1fc32378e4a1f5609f9ae33c6929ec5" ++
    "de31d1200d9b9bcda1eccc592a7986bb0bc995afff695e7576035dc0852ed714be92ac7a0cea5f7695a39cf465edfdfa" ++
    "be44e3815c097d79177258c39f01d5ee8dd95df266631571fc31339a549b9b53dc99e149e5238524c8baf4aa0704444f" ++
    "0ae74eb3c6dcb84e397263f87131bd3833689c4073258480a7356df10c7d862770dd18029067b0c80f36e24fb5553ee9" ++
    "e9d98c98780b09fb62dd25978cc5604aef48ea166e9fbdfdf6697d043a10f1fd77f3dbffaa209b6ce51942c0f8527ca7" ++
    "4673dab7f4fa86fa9bcf76b083cc3625e4e4b55d3fcf43e2fdc274b2de08f2c97be8863172b6f8575ffb5e978ec86acb" ++
    "b55b4a1940127ca22b91bceaf90a2b1ce96934c8aacb8a082b26615a55da07d78ee746451750c74b2ec568ab1fab29d1" ++
    "0cebb5a970046b983a8753b83807ab66e5943c9f7cc48260a146bf91eb684398eb5e1112f399482e8c3fcf9db3021d51" ++
    "2ec78504307ed2b92c19ea22e1206d8f6fe264786194e961e53b5f828c73a327cb7f6719f1696dbaf7e98a4795d55b31" ++
    "b07c6439ac3886f6f7e6b8079c2f20e7404d2d5e4e205de13709e353b23157102bcd4ad567293592f7d1de81f0164efd" ++
    "12409a30d40d0b090e011d841e18ef6d797aed4f59b443f40089d39c7ef032906a8138b22e17cadc3e1b12578825fa8f" ++
    "8956c2a6bf1e2ac62c640d5b3f1fba28fc2c12378a26051b0bf3cd1b8b0af0ab5ca787b557c6916fe4a58f275b00f68d" ++
    "398c84e57cb2157b1b5fbd99abe09c13d692e16748a6c5f0ac71166f600dd84407fd013d88e98939bc9ead57f4dc7f4c" ++
    "a642fd8724c61aeeeaedf6524933120873f20ef0bf4626bd8e3085cc6f51934978776f8b8409b7d9e281fbaad9c6b924" ++
    "bcc29f592fdf22aeb68d88cf6fa0d235b1284c58aa4d259683093a2b5bc78bb9e13a8783e1c2439bed88d2eee332afa4" ++
    "d7a8e93c705725f8762f7ebd8dad63910d9f9c7edf20c1a30f84446adeee125bf61019a7a34f225f51d241e2de2f0520" ++
    "0a070d643ae2b613d8dfe9cbdb7b76c70749352383ed34f3c31fdb00146bcf87efd7d3af9098de32b2e8ba8e23a785be" ++
    "796871251e56c7b4c21c80dd6be284d6350d0f36819c0f5e862d38ef3110e4de5975924f07feda7568b5fa42cd886c60" ++
    "ca8cdfc5c4d21cbf7832b0ac0ab54109a3fe7dff4638edd1fefdc502ad7c3d6c2479a530c4c475efe268b1553703c5df" ++
    "5d58b7629e9cdccd4313778cde69e9553880d1862f6f44ff62a7c15368cea16ec0700273dcf8dd22363227bb6a14f6c6" ++
    "c89994371678bbd71c1da5703399d562b5335455bc1dd60284d641e78f02ec73bb9234b054806a16aef4560ee8ca7525" ++
    "de4da27ee126716692389eac6cd7ff87f182b4aae3167d36f46ed8e2c6903b466d021f81aa9d3e822384e75d8cacb7f5" ++
    "de8e561767bb09a4eaad21098bbec136cefe46fadcadec628040210dead92fbe3ef0696d94f9b239f10e282efdea033a" ++
    "b67b9dbdde228e57bb3ffcf6b779767e99748451a10d3cf5fa97a6c52e1475f3e1dd10204b0a96a582c9f86f5e3b702f" ++
    "ffd9c839d6cda1f93c709c1376ffd4a2e95598369d4438457df6e1b9b20c122e80706039b44eeb84616033f93a75e19a" ++
    "83adb119887aff6c63da3e09e364fcb4910c51d167cb94390900ec834f46818e335d75f7ebe14644307c09d50faf34b4" ++
    "69e0f7b55cd18bb0c8e09a5f1a7aa23c320446af750279c6453657a2fdafbca9c1be673842b83d807775643cc6213864" ++
    "0bfcbadada35acfed38889637e50cdfdd177ef1dfbf6cbdb1dfa8871b92911e2f93226da30160a1e4920cfb4804fc3bd" ++
    "c772b5d9e571e121529efcd6de13e9b1b2b579798e2b67613e430d73aeecd01f01d9258c745666f86d0dd40b77b99212" ++
    "f3108fda571e8e90a08eac53af06a67b6234307fd9a2827195d698c1d329dfe13f7c7a5bd20cd1ad761c5103d15519b4" ++
    "4643c896d2ee55b1ad6a3b1c31c8c74e92e3b6b64fbf5e091ab54fae74a556f837e727b903fa87ca7480d6c96a4fc8c1" ++
    "50b3f5c99186f8e2d7a3838585abfce347cf938e482d77508b6e6b41cf14d4137566301d86609a5d696aa5e938c49da0" ++
    "65e2194894f1bb9255e00c07773c7b1deef0506f0f8c3532567361a5a3e2795d1d1406d02a47ca0827a13ff2a629b751" ++
    "f5195ea34a5b9281f8e61fc98320b5cd3a9015073bf459381aca6335e5ec7f1487a43d2f8494099efb4cd0fcdc6cc823" ++
    "c00a20caeef07b0e30545d2d93a646b749c17c595ec019534637dac26d475ed3bbc2054989a4d61b43417efa20085f14" ++
    "cfeb1038e19781d6c1703afde79268224f320af0f08dbdf2c1e6fb78a1787b2e590206d92952b191d5eb6f974969d439" ++
    "0ac10efb570e2dd21b2247b48ea2a3d704812fc006b1162b5077416e46d67f8663880b0f8d56a30a2fa081b1fcdcdf5a" ++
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

#guard run (verify lowPublicKey 658 message lowSignature)

-- Rejected: another message; one bit flipped in the randomizer, in a chain value, in the path.
#guard !run (verify lowPublicKey 658 message.reverse lowSignature)

#guard !run (verify lowPublicKey 658 message (lowSignature.modify 0 (· ^^^ 1)))

#guard !run (verify lowPublicKey 658 message (lowSignature.modify 96 (· ^^^ 0x80)))

#guard !run (verify lowPublicKey 658 message (lowSignature.modify (SIG - 1) (· ^^^ 1)))

-- Rejected: another leaf index (`657`, `658 + 2^31`, `2^32`, `2^32 + 658`).
#guard !run (verify lowPublicKey 657 message lowSignature)

#guard !run (verify lowPublicKey (658 + 2 ^ 31) message lowSignature)

#guard !run (verify lowPublicKey (2 ^ H) message lowSignature)

#guard !run (verify lowPublicKey (2 ^ H + 658) message lowSignature)

-- Rejected: one bit flipped in the key's root, in its parameter.
#guard !run (verify (lowPublicKey.modify 0 (· ^^^ 1)) 658 message lowSignature)

#guard !run (verify (lowPublicKey.modify N (· ^^^ 1)) 658 message lowSignature)

-- Rejected: a signature, a key or a message one byte short or long.
#guard !run (verify lowPublicKey 658 message lowSignature.dropLast)

#guard !run (verify lowPublicKey 658 message (lowSignature ++ [0]))

#guard !run (verify lowPublicKey.dropLast 658 message lowSignature)

#guard !run (verify (lowPublicKey ++ [0]) 658 message lowSignature)

#guard !run (verify lowPublicKey 658 message.dropLast lowSignature)

#guard !run (verify lowPublicKey 658 (message ++ [0]) lowSignature)

/-! ### A signature of the pruned key over the last three leaf indices, at `2^32 - 1` -/

def highPublicKey : Bytes := hex "51f2156e879d5ccadff172e9e3eada9d0b6e1d4d14bfbfbd68dd8b9c2a6a7742a8e607be430b8514"

def highSignature : Bytes := hex (
    "04ab0653fcdca0f859f539c1220adf7f7825b9560a42964d6f9c4b0e3afa8947f167ba4e576e5adf994db4500e939684" ++
    "d72526a5784452c7395f4ea4106b052d3f3da9a52cecd3cd70b4252e28a95076859846b27e74e9cc7e5bb7a49e7a752f" ++
    "8f179109708c9ad20232062bc0ca48c7d34d6d4bcf3dd7b30a47bd4fa244bad3bdc0def22b4fad4631ea40d15f434c2a" ++
    "7929734741120f43909e84bbcee8798cf5c8cc85ef8b8e64697798a37550133637d5de205d5c002dce415d3831ed8d2d" ++
    "dacbcd3adf86478bc2a216b20ac308159824a8aa0bd413d52c50fac6bf9f0b7adfef9f15c89ddf363d8dc9ed776883b2" ++
    "e9340925e38502461088587d9fc50d3a88744a0cf9be7d8654a0c143f4f4689de7b9ed312b56038de566cbedc62b0653" ++
    "19416173d93641b321cb93826d49f15496e22329ab179295e0ea2a25d04c2a030f2e50868afcd9f97848281d990c76f2" ++
    "41c539230019eb8e7c01859840224991c9e889713b66fdb7241a4d97b576316f5f977782212341a3b2a2e8d670ee8483" ++
    "3392a9d02b6e12a14a717510d5064782c0fed5a1ad7ae33549931f97a30359b62f00634cd5cf13ac5089686bdb41d020" ++
    "341c634ea5b2f1df9bb8cb1f98969c26cae5a616aafeb029a99601f04eda81a18681d4c473ee464f7288206629bb0a7d" ++
    "eb6db20e74232610d74e80eb4bcbc229b17d76f19b347c965fdc96b31059b94ed11de9e58db8dfaf629b2a55b1247862" ++
    "b11588b9a7bfdbd20901b6adc5973f17c0a586df62c13e064110fdcf64be7783c5a9661f9eaa71f154f77820cf31a8c1" ++
    "5eab4cb780097ccfce8e373ced4fa83860cbca86db8c2e35d73bb1cd07f3e0e874ec6e5d5c6f5d308005a34317457fac" ++
    "2cfd4397eb443dc95f4392162b51d4e78aa6248e0a5f96d309e23b7d790ab984387d890f7fa02e55f3527b4aaed69b56" ++
    "355e6734cf69356c782ad36e2dfcf4613600a0b279380e07ab98eca3ffba1c5ca99cf5ec809df958e33c2690fb77c982" ++
    "a24211d50aa7b4a786b773fb3df1226ed76556c3e5745a2b6025123c7bed6ce58f8e3107caea8925660542dc263a6812" ++
    "878c70831e51f05c2c75b345966483ae0699e7254453751bb7bd8eadc778907e8950f4a4e1a7369ae61977b6c71b9c1c" ++
    "f2831246cd7093af33f79f334fb602579c7147e09ded2c26314b033b838d9c358806076222138b38479186d604e02ecd" ++
    "ed6803ddf621bdab6451c123052d086ccb5c96ad76737792329fd9c5c0d5e9168e359b92090d681b824679f0206a14b2" ++
    "a6493fcbe6369fc17cad6cb6522537dccec7ed00af01ad8007b3a639e0a63dabfd26976f555f38ace72a7470e305225a" ++
    "309a06d42d83709719e9273114f56c14050dcfa083f77fab398fcf3dd6f499449ddf30efb5dfc769774aded0909e9e56" ++
    "5c718822e6ce774962c0b9d19e33df6264f142a73e81fff9d3ae11fa8fa52d62020b211b738ffab0fdf4717b3abcb84d" ++
    "5bbd36a6351cf304f9b02bcdad3362639b98b8230dd1d0444949d6d9fde0e754d2ee7b359f9d5b57e8f158d94ffa8e46" ++
    "63f10292666db72b5d9a3592fd62c382d4c4b56dfaf26720604043999d31095a530d7ecb3c03af3239bc61744aee7a30" ++
    "3ea023633a520907c0e3e471f4183aff8a56529251f44d9bcf354cd8345013b02dd0bdf295cb71332438946b1d7ad892" ++
    "0dbd6714a5ca409acb38a38e8441f56f1053eb5a9359df01955efe11cb2f86a34c61970a72472c97f2cb35881a9648a3" ++
    "b88a8930ca9e9a7da9c1263adf5187ae2f1d2a48eccc2ff8d6d0baa440b5f046ae535b6b1b6a0584efc3ec4014fa9b3f" ++
    "526bcecaca73237b4e454a352d00475468008e76aabc1b046f3a01abf2804ed9d71c47853be3b7ca5eb20444aa2d361d" ++
    "f8550d6c5684e799bc8d27b31963414444a2889fd64bc6150703093b4cedf516257b4280fcdf5b36977da86e3595f54b" ++
    "7d7a0bcf820f43416174e70d8616ad2851bf12682ab97842a5dc6a07049e0c51f8c25a94f3a738afc7245ce54a2406a5" ++
    "8aea50f616402661dd633ed881b0045b4aa878dbdf39c2ac9f308ab6c61c1c41e06dda603d64a0d65aaa8ac44f4be8fa" ++
    "ff05c3a568778c9589a8fe780f553c31fad038b9eca5e9218e97b100113853d5173d5fa5bfb5849dcf030ffe02cd8461" ++
    "12a72dc9a0690bf6da4cddd61e4d16b468d34e719660f42a914623e2a37b06cc31252d5039a8fe3b481285a208d26ea1" ++
    "7d76e1fe4183e93f7918676b8d7f00ee2d536a9911aba0a1e457ea26bf6e62413013073c05c29e861c9aa90c4633ca7d" ++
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

#guard !run (verify highPublicKey 658 message lowSignature) ∧
  !run (verify lowPublicKey (2 ^ H - 1) message highSignature)

/-! ### Digit sums `T - 1` and `T + 1`: only the sum check rejects -/

/-- `highSignature` with the randomizer replaced by the first from zero whose digits sum to `159`,
3234, and the chains opened at those digits. -/
def sum159Signature : Bytes := hex (
    "0000000000000000000000000000000000000ca2e2f281ea016fb9d802d3be8b2315bdcebaeede8652050bcfa982ca43" ++
    "8134204d5f59b13b10fe2a13d4dc6098b1bed09a8e8486851c64b85d55b562a7859846b27e74e9cc7e5bb7a49e7a752f" ++
    "8f17910920fb4540d5dbdf85d597caaed80e91c588fce6b20a47bd4fa244bad3bdc0def22b4fad4631ea40d1169e28f7" ++
    "7a94654a3b2a9a9d1e0bb96fa24ebf4ef5c8cc85ef8b8e64697798a37550133637d5de20ed19ad0ff71e77ad03fa9f84" ++
    "e60528ca1d4d03ae1a4a2742d45fbd5c46dc3bb8cdfb716a7fb0b8920823a6bf52adc8e9b9c34890b869744860bf19e3" ++
    "e9340925e38502461088587d9fc50d3a88744a0cf9be7d8654a0c143f4f4689de7b9ed312b56038def4b60f4f912054a" ++
    "1d783c47b8528f1150634b877bc702376d28f0e7f1e8ebe3bf6257d9ff826c880f2e50868afcd9f97848281d990c76f2" ++
    "41c539230019eb8e7c01859840224991c9e889713b66fdb736d462a1430229387b214eecdc11dfcf750f98c34f5740c0" ++
    "4eb68079e34f643a7574838ed3785b22db98d551d6411a0a9e0dcbfac512b6319ba69d3956df9e21b93fe5b96181c2ff" ++
    "5d1ba8f58550fcf4f628e5927f77dcca833c3ae820437a8477948a7ac2fb0e430235baa762258d3c5f73ab117614a098" ++
    "eb6db20e74232610d74e80eb4bcbc229b17d76f1e1b33d6bf09ce59d39f3b9aae70708b29a95f588629b2a55b1247862" ++
    "b11588b9a7bfdbd20901b6adc5973f17c0a586df62c13e064110fdcf64be7783b466f7da133a1e1b7c39f9a3bf3c5de9" ++
    "d2a6841ab10bafb8fd5a6bf65ef497430f28444cc71f6681840a5498f41692b04f8e8f735562a6ed039ecdd06c18b7b5" ++
    "7cc04a09369f3383b32e91488764f995e050196a664e78275a76b473ce89d93cb59d01597fa02e55f3527b4aaed69b56" ++
    "355e6734cf69356c38854a20f129f3af44422bcdaed3495d8d68c658d26e437971d31bb1f51d551dcea73866d48eba4b" ++
    "a24211d50aa7b4a786b773fb3df1226ed76556c3bf32e31c9ca8ebea46b5d59e5bf75e9bcfd5ec1e33775969b4d47dd7" ++
    "2bbf496560e5cd6581091488966483ae0699e7254453751bb7bd8eadc778907e8950f4a4e1a7369ae61977b6c71b9c1c" ++
    "f2831246e0e41d67871fd11b54ae1c99b5fa31abc097cd3e314b033b838d9c358806076222138b38479186d604e02ecd" ++
    "ed6803ddf621bdab6451c123052d086c927a51aceb7e590ebeee411e43c0af6e7f9f4ee8090d681b824679f0206a14b2" ++
    "a6493fcbe6369fc14ddff92e708151bf665bb59279958b8c6cd71d20e0a63dabfd26976f555f38ace72a7470e305225a" ++
    "309a06d42d83709719e9273114f56c14050dcfa056d881129a5bac956bb21f40510c11e2f3f01b2fd2fa14ab91c12173" ++
    "62472aaae10c33056512daf09e33df6264f142a73e81fff9d3ae11fa8fa52d62039d0db5a3c7fc607a395bc8e494640c" ++
    "12770236562b62bed05982779d02c9571ca5bbc613528c4d45269915affabe8aecd57ffa52d0dc33304dc45488294221" ++
    "5bf22068e072dd5f2db68b2e309896c68ad311c148dfaf1fad1974f8f57ce7e23a50736239b41bf32514e862dc718a05" ++
    "1ddf1074c300697bc0e3e471f4183aff8a56529251f44d9bcf354cd830ae5cb48a45c014d4aab9c7b49a21248ae6cb2b" ++
    "0dbd6714a5ca409acb38a38e8441f56f1053eb5adc099b771a723ab44ba8a497d99d831ea33039fcb8cde2f6f7437106" ++
    "47448ceea21f04681d2cfc1c22a9cd1fd6199bd2366afea32ec2cfe3f86e0347f9392626fadffe15730bf611fb631ea1" ++
    "0524d2d4ca73237b4e454a352d00475468008e76aabc1b04dd9ae1df16be7c270613972bc51301641002f924e964ff03" ++
    "5ecdd6f5100f35294aac7947aa06b5207dcec6480051161e4940aae1e9711113aae9572bcf7d640bc512cad3edd4b8eb" ++
    "8b145228b2581083d3b439a26099b566559621471d368ea285bd29d6049e0c51f8c25a94f3a738afc7245ce54a2406a5" ++
    "e79598a619ec54fe18fe9d3eb89dadca34c44e5e11a3c8cae70206365cf357eb4581dcabb5228189fb27f7121db42f4a" ++
    "8ec59d6e10185726d197d0fd0f553c31fad038b9eca5e9218e97b100113853d560c4618d472bd6270663ec2a54b8b344" ++
    "cc614059a8ff9d03919f8b8f83ba24fb361d09b46917e4dd914623e2a37b06cc31252d5039a8fe3b481285a208d26ea1" ++
    "7d76e1fe4183e93f7918676b8d7f00ee2d536a9911aba0a1e457ea26bf6e62413013073c05c29e861c9aa90c4633ca7d" ++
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

/-- The same at digit sum `161`: the randomizer 48226. -/
def sum161Signature : Bytes := hex (
    "000000000000000000000000000000000000bc6253de79de5cb336ea5c12d98eb590c65dbe31c0a1994db4500e939684" ++
    "d72526a5784452c7395f4ea448fce28c98759578fd627dce6d7dc709d7969863ed1f5dba2a1ab451b08e516f5cd6d457" ++
    "11987d00e7c62bd75daf9d82f06aa7427a4357e5de2ee93d0a47bd4fa244bad3bdc0def22b4fad4631ea40d197098744" ++
    "0e8ab348e752206b55c0169534440569b8eae8ddc6060e629c8257c056f5d683fdc3932f5d5c002dce415d3831ed8d2d" ++
    "dacbcd3adf86478b1a4a2742d45fbd5c46dc3bb8cdfb716a7fb0b892bd3ae07a6fad8e0c8339af5824d014a289cb657a" ++
    "653f3aeb6f832a963e6a2bfecc711d68aba190eff9be7d8654a0c143f4f4689de7b9ed312b56038de566cbedc62b0653" ++
    "19416173d93641b321cb93827bc702376d28f0e7f1e8ebe3bf6257d9ff826c88d96b5940830c887c38aab5e709370807" ++
    "c44e23b89f0a44d23bc40c3c3b14f317398bfb7607c3c30f241a4d97b576316f5f977782212341a3b2a2e8d64f5740c0" ++
    "4eb68079e34f643a7574838ed3785b22db98d551d6411a0a9e0dcbfac512b6319ba69d3956df9e21b93fe5b96181c2ff" ++
    "5d1ba8f58550fcf4f628e5927f77dcca833c3ae820437a8477948a7a4eda81a18681d4c473ee464f7288206629bb0a7d" ++
    "e0e26088f45f6cde8f921f41750ef6e47badf956e1b33d6bf09ce59d39f3b9aae70708b29a95f588afc912e256f27eea" ++
    "df22435c4f40b59275f4c590fcd033c16a5f920ce6de45bb326aef0881a79ca7e24e81896ef2a61e2a0f5b21d67d7c89" ++
    "49f4facc5d29d8d30785e67459d07b1ab4bf01706d393012a10130e7fec574ae84d4db6b279bb0425faae6536c18b7b5" ++
    "7cc04a09369f3383b32e91488764f995e050196a664e78275a76b473ce89d93cb59d0159d6ba3a90776a79f2d93b126a" ++
    "2f7f4dcd5ee7fc6938854a20f129f3af44422bcdaed3495d8d68c658d26e437971d31bb1f51d551dcea73866d48eba4b" ++
    "a24211d50aa7b4a786b773fb3df1226ed76556c3e5745a2b6025123c7bed6ce58f8e3107caea892567cbcd1af7059f3e" ++
    "cd8147bfa956209e73476b1b966483ae0699e7254453751bb7bd8eadc778907e8950f4a4e1a7369ae61977b6c71b9c1c" ++
    "f2831246e0e41d67871fd11b54ae1c99b5fa31abc097cd3e314b033b838d9c358806076222138b38479186d6aea65534" ++
    "52e8b553bb78214d4adc10428b3cb8f9915499df79949296a76ec0eb86940e3207929c6007cf3ed9cade6bf141f69fe9" ++
    "78a017b71c0106ea7cad6cb6522537dccec7ed00af01ad8007b3a639099851bd5278db1ed9bce9188b5a73de120e268f" ++
    "309a06d42d83709719e9273114f56c14050dcfa05dabab54711a24211d013a1e81e371f0413621ed774aded0909e9e56" ++
    "5c718822e6ce774962c0b9d19e33df6264f142a73e81fff9d3ae11fa8fa52d62ae8683551d625a164cb11b999368b62d" ++
    "3fa15690351cf304f9b02bcdad3362639b98b8230dd1d0444949d6d9fde0e754d2ee7b359f9d5b57e8f158d94ffa8e46" ++
    "63f10292666db72b5d9a3592fd62c382d4c4b56dfaf26720604043999d31095a530d7ecb3c03af3239bc61744aee7a30" ++
    "3ea023633a52090745e707066235f91f7c46879c810e81b79dcd0223345013b02dd0bdf295cb71332438946b1d7ad892" ++
    "1405dc2799b90139fca2cd8d6bdad446ab4385afdc099b771a723ab44ba8a497d99d831ea33039fcd4eda08f91f08f17" ++
    "047d0a8402ecbb0f3d69d81122a9cd1fd6199bd2366afea32ec2cfe3f86e0347f9392626fadffe15730bf611fb631ea1" ++
    "0524d2d4efb7444b746e90999799c2e33703c8560fde91a86f3a01abf2804ed9d71c47853be3b7ca5eb2044453d20132" ++
    "b7d1446f93a88735f143baf0dba99e321f94b10dec49b8710455f7aa94ed63c3fe386ebcfcdf5b36977da86e3595f54b" ++
    "7d7a0bcf820f43414af04f77d3345a62334a6ebdcc11ac4615469ac7049e0c51f8c25a94f3a738afc7245ce54a2406a5" ++
    "8aea50f616402661dd633ed881b0045b4aa878dbdf39c2ac9f308ab6c61c1c41e06dda603d64a0d697fcb819f2d84c3a" ++
    "f8c5d50825a4cd74a751db550f553c31fad038b9eca5e9218e97b100113853d560c4618d472bd6270663ec2a54b8b344" ++
    "cc614059552f2e7753a9f0f98c0b99a2339f0dbc61c5faf1dac01f4acb5bc808657130451593b6dfcf60af8f08d26ea1" ++
    "7d76e1fe4183e93f7918676b8d7f00ee2d536a9911aba0a1e457ea26bf6e62413013073c05c29e861c9aa90c4633ca7d" ++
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

#guard sum159Signature.take N = be N 3234 ∧ sum161Signature.take N = be N 48226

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
of `rootBitPublicKey` sum to `T`, 34469, and the chains opened at those digits. -/
def rootBitSignature : Bytes := hex (
    "00000000000000000000000000000000000086a5e2f281ea016fb9d802d3be8b2315bdcebaeede86917ab66d4d49cf3b" ++
    "c852383c302042ecc16cf9ce3ca704880ad5d1ce40a8c6b41866bfeddd78bb23cb2a5480212489a7b870ea7aad2d9697" ++
    "999d5258e7c62bd75daf9d82f06aa7427a4357e5de2ee93ded382d60af0c07bf062a5580507078c8db7f6c2e281dae85" ++
    "4a3d961a998f43241ffe07834dd48ecbb8eae8ddc6060e629c8257c056f5d683fdc3932f931a3b109a61fb98a92221b0" ++
    "8071c8bb55c9abbac2a216b20ac308159824a8aa0bd413d52c50fac60823a6bf52adc8e9b9c34890b869744860bf19e3" ++
    "653f3aeb6f832a963e6a2bfecc711d68aba190ef016702de3c0d2fc4a2b5cd02cbf21207322fa751711aad42cda30d82" ++
    "5f06516ea8d7fad6ef1734e96fd50b7b55678ab401c36634da2d3398729593040f2e50868afcd9f97848281d990c76f2" ++
    "41c53923f0cbfbd98a9dc66a8ca16ef0e8b0c4da86f0a4e3241a4d97b576316f5f977782212341a3b2a2e8d670ee8483" ++
    "3392a9d02b6e12a14a717510d5064782db98d551d6411a0a9e0dcbfac512b6319ba69d3956df9e21b93fe5b96181c2ff" ++
    "5d1ba8f58550fcf4f628e5927f77dcca833c3ae820437a8477948a7a4eda81a18681d4c473ee464f7288206629bb0a7d" ++
    "eb6db20e74232610d74e80eb4bcbc229b17d76f19b347c965fdc96b31059b94ed11de9e58db8dfaf629b2a55b1247862" ++
    "b11588b9a7bfdbd20901b6adc5973f17c0a586df62c13e064110fdcf64be7783b466f7da133a1e1b7c39f9a3bf3c5de9" ++
    "d2a6841a80097ccfce8e373ced4fa83860cbca86db8c2e35d73bb1cd07f3e0e874ec6e5d5c6f5d308005a3436c18b7b5" ++
    "7cc04a09369f3383b32e91488764f995e050196a664e78275a76b473ce89d93cb59d0159d6ba3a90776a79f2d93b126a" ++
    "2f7f4dcd5ee7fc69782ad36e2dfcf4613600a0b279380e07ab98eca3ffba1c5ca99cf5ec809df958e33c2690fb77c982" ++
    "eefb9dbda7a101d7327c0ccb3e5c80351823e8b60fcc9a860d3e7fee8068aff2d8cb8f9c1626beb433775969b4d47dd7" ++
    "2bbf496560e5cd6581091488966483ae0699e7254453751bb7bd8eadc778907e8950f4a4e1a7369ae61977b6c71b9c1c" ++
    "f2831246a8bf88fb4b0acdbb53b68db0c23684089f95c9b1898d15b123af883873d742801b4f201fa8de4d3648619ad5" ++
    "511fe7304e26d16815460a9acf08168e927a51aceb7e590ebeee411e43c0af6e7f9f4ee81429275a2d9fb8e37a5fd3ca" ++
    "76377d8b719a0c0e4f4854a786e1a771cca47ec08fd2c7c646cde908e0a63dabfd26976f555f38ace72a7470e305225a" ++
    "309a06d42d83709719e9273114f56c14050dcfa056d881129a5bac956bb21f40510c11e2f3f01b2fd2fa14ab91c12173" ++
    "62472aaae10c33056512daf09e33df6264f142a73e81fff9d3ae11fa8fa52d62ae8683551d625a164cb11b999368b62d" ++
    "3fa15690562b62bed05982779d02c9571ca5bbc613528c4d2967c12b60c8f5a132a1d1a28940cbcb5eecbc46fecf1aba" ++
    "1a6179fe3cc1f28addaf25f7e75e6fa28ad311c148dfaf1fad1974f8f57ce7e23a5073623c03af3239bc61744aee7a30" ++
    "3ea023633a520907c0e3e471f4183aff8a56529251f44d9bcf354cd830ae5cb48a45c014d4aab9c7b49a21248ae6cb2b" ++
    "1405dc2799b90139fca2cd8d6bdad446ab4385afdc099b771a723ab44ba8a497d99d831ea33039fcf2cb35881a9648a3" ++
    "b88a8930ca9e9a7da9c1263a22a9cd1fd6199bd2366afea32ec2cfe3f86e034786ae77b30d4b67f743467a289206d031" ++
    "8b40d2a27ef5530ac697c16f450f31aa40093094d1dbb3c36f3a01abf2804ed9d71c47853be3b7ca5eb20444aa2d361d" ++
    "f8550d6c5684e799bc8d27b31963414444a2889fd64bc6150703093b4cedf516257b42809261074b20be4f0fbd659ba6" ++
    "1c38e1ecf5f3a4b04af04f77d3345a62334a6ebdcc11ac4615469ac7c0147bb0cb31f4215f4cb329a5e423c086618ef7" ++
    "8aea50f616402661dd633ed881b0045b4aa878dbdf39c2ac9f308ab6c61c1c41e06dda603d64a0d65aaa8ac44f4be8fa" ++
    "ff05c3a568778c9589a8fe780f553c31fad038b9eca5e9218e97b100113853d5173d5fa5bfb5849dcf030ffe02cd8461" ++
    "12a72dc9d8254ed4008e2a35fe125250e30f4bb241c878313f41d494754b6e34519bec45c639f16d549b51e708d26ea1" ++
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

#guard rootBitSignature.length = SIG ∧ rootBitSignature.take N = be N 34469 ∧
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

/-- The base of the randomizer of `message` at `658`: the search starts from it. -/
def R0 : Bytes := hex "aa89439842c0e6c0f8294bfab12045d2c1d16f6f"

#guard (run (keccak256 (lowPrf ++ lowP ++ FRAME ++ message ++ be 4 658))).take N = R0

-- The search of `sign`: 7 attempts, the randomizer `R0 + 6`.
#guard toNat (lowSignature.take N) = toNat R0 + 6

#guard run (randomizer lowP (lowPublicKey.take N) 658 message (toNat R0) 6 0) = none

#guard (run (randomizer lowP (lowPublicKey.take N) 658 message (toNat R0) ATTEMPTS 0)).map (·.1) =
  some (lowSignature.take N)

-- `sign` reproduces `xmss.py`'s signature: the one evaluation that rebuilds `2^10` one-time keys.
#guard run (sign lowSecretKey 658 message) = some lowSignature

end Tests.Spec
