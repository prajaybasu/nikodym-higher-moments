module
public import NikodymStatement
public import NikodymTheorem

@[expose] public section
namespace NikodymEndpoint

theorem main : Statement := by
  intro d hd η hη
  obtain ⟨q₀, hq₀⟩ := NikodymUniform.nikodym_uniform d hd η hη
  refine ⟨q₀, fun F _ _ hodd hq => ?_⟩
  classical
  simpa [NikodymUniform.IsNikodym, Nat.cast_sub (show 1 ≤ d by omega)] using hq₀ F hodd hq

end NikodymEndpoint
