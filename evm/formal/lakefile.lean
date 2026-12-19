import Lake
open Lake DSL

package «leanxmss-evm-formal»

-- The EVM semantics and its program logic.
require «EthLib» from git "https://github.com/ethereum/EthLib" @ "9a8d48950aed60146249ed2335cb9ad56945dc2d"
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
