import Lake
open Lake DSL

package thinMatmulLean where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib ThinMatmul
