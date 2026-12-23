import Lake
open Lake DSL

package «leanxmss-evm-formal»

-- The EVM semantics and its program logic.
require «EthLib» from git "https://github.com/ethereum/EthLib" @ "e749ea9bf01147b44646a4d334f3a7481a0f0d5e"
-- The scheme and its Keccak-256.
require leanxmss from ".." / ".." / "formal"

@[default_target]
lean_lib LeanXmssFv where
  -- EthLib's modules use the module system, so the modules that import them do too.
  requiresModuleSystem := true
  -- The options of `formal/`: every name is bound.
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

/-- The checks of the statements, of their axioms and of known answers. -/
lean_lib Checks where
  requiresModuleSystem := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
