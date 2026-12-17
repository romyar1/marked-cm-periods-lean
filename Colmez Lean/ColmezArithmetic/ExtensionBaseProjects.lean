import ColmezArithmetic.ExtensionBaseLift
import ColmezArithmetic.StageBaseFrame
import ColmezArithmetic.PrimitiveChart

/-!
# Principalizing all projected Lie ideals in one field

The projection of the lattice onto a coordinate is generally larger than
its intersection with that coordinate line. Here it is the projections
that must become principal.
-/
noncomputable section
open New New.Arakelov NumberField
open scoped Classical
namespace Colmez.Generator
variable {E W : Type} [Field E] [NumberField E] [Field W] [CharZero W] [IsAlgClosed W]
    {K : IntermediateField ℚ W} [NumberField K] {n : ℕ}
    (X : HodgeChart K n) {e : Fin n → E →ₐ[ℚ] K}

set_option maxHeartbeats 900000 in
theorem principal (h : CyclicFrame e X.lattice) :
    ∃ (L : IntermediateField ℚ W) (_ : NumberField L) (hKL : K ≤ L),
      ∀ (T : IntermediateField ℚ W) [NumberField T] (hLT : L ≤ T),
        letI := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
        ∃ b : Fin n → T, Projects (X.extend T).lattice b := by
  let I : Fin n → Submodule (𝓞 K) K := fun i => X.lattice.map (LinearMap.proj i)
  have hi (i) : ∃ c ∈ I i, c ≠ 0 := by
    have hx := (h.primitive i 1).mpr (Subring.one_mem _)
    exact ⟨1,⟨_,hx,Pi.single_eq_same i 1⟩,one_ne_zero⟩
  obtain ⟨d,hd0,hd⟩ := exists_denominator_of_fg X.lattice X.fg
  obtain ⟨L,hL,hKL,hgen⟩ := Principalize.exists_generators_extension K I hi
    (fun i => ⟨d,fun he => hd0 (by rw [he,map_zero]),by
      rintro _ ⟨x,hx,rfl⟩
      exact hd x hx i⟩)
  refine ⟨L,hL,hKL,fun T _ hLT => ?_⟩
  let := (IntermediateField.inclusion (hKL.trans hLT)).toAlgebra
  choose b hb hq using hgen T hLT
  have hmap (i : Fin n) : (X.extend T).lattice.map (LinearMap.proj i) =
      Submodule.span (𝓞 T) {b i} := by
    rw [X.extend_lattice,Submodule.map_span,← hq]
    congr 1
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x i,⟨x,hx,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨b,hb,fun i => ?_,fun x hx i => ?_⟩
  · have hmem : b i ∈ (X.extend T).lattice.map (LinearMap.proj i) := by
      rw [hmap]
      exact Submodule.subset_span (Set.mem_singleton _)
    exact hmem
  · have hmem : x i ∈ (X.extend T).lattice.map (LinearMap.proj i) := ⟨x,hx,rfl⟩
    rw [hmap,Submodule.mem_span_singleton] at hmem
    exact hmem.imp fun _ => Eq.symm

set_option maxHeartbeats 700000 in
theorem principal_pair (Y : HodgeChart K n)
    (h : CyclicFrame e X.lattice) (k : CyclicFrame e Y.lattice) :
    ∃ (T : IntermediateField ℚ W) (_ : NumberField T) (hKT : K ≤ T),
      letI := (IntermediateField.inclusion hKT).toAlgebra
      (∃ b : Fin n → T, Projects (X.extend T).lattice b) ∧
      (∃ b : Fin n → T, Projects (Y.extend T).lattice b) := by
  obtain ⟨L,_,hL,hx⟩ := principal X h
  obtain ⟨F,_,hF,hy⟩ := principal Y k
  let T := L ⊔ F
  have : FiniteDimensional ℚ T := IntermediateField.finiteDimensional_sup L F
  have : NumberField T := {}
  exact ⟨T,inferInstance,hL.trans le_sup_left,hx T le_sup_left,hy T le_sup_right⟩

end Colmez.Generator
