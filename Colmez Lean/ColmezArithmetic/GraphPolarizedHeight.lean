import ColmezArithmetic.GraphPolarizedPair

/-!
# A presentation with a common algebraic polarization at the marked place

Simultaneously principalize the projected Lie ideals and construct the
two de Rham lines. Only after this last extension do we choose the dual
families used for the metric, keeping the distinguished pair fixed.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez
attribute [local instance] PresentedPair.abelian PresentedPair.abelian'
  PresentedPair.action PresentedPair.action'
  PolarizedCharts.abelian PolarizedCharts.abelian' PolarizedCharts.action PolarizedCharts.action'
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] (η : K →ₐ[ℚ] ℂ) (S : EmbeddingType E)

def PolarizedHeight (h : ℝ) : Prop :=
  ∃ (_ : E →ₐ[ℚ] K) (L : Type) (_ : Field L) (_ : NumberField L) (ψ : K →ₐ[ℚ] L)
    (σ₀ : L →+* ℂ) (P : PresentedPair (fun i => ψ.comp (typeLabel η S i))),
    (∀ x, σ₀ (ψ x) = η x) ∧ h = faltingsHeight P.A ∧ P.PolarizedFamily σ₀

variable [IsCMField E] [IsGalois ℚ K] (ρ : E →ₐ[ℚ] K) (ψ : K →ₐ[ℚ] L)
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (lift : CMExponential.SimultaneousTransport)

include ρ lift in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 1700000 in
theorem PolarizedHeight.of_lines
    (C : PrimitiveEigen A (fun i => ψ.comp (typeLabel η S i)))
    (D : PrimitiveEigen B (fun i => ψ.comp (typeLabel η S i)))
    (σ : L →+* ℂ) (hσ : ∀ x, σ (ψ x) = η x)
    {Λ : Submodule ℤ (Fin (typeDimension η S) → ℂ)}
    (U : CMExponential A (fun i => ψ.comp (typeLabel η S i)) σ Λ)
    (V : CMExponential B (fun i => ψ.comp (typeLabel η S i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ))
    (hp : U.PolarizedOver V) (h : U.ExtendDiagonal V) (k : V.ExtendDiagonal U)
    (line : DeRhamLine _ (lieLattice A C.z) C.stable)
    (line' : DeRhamLine _ (lieLattice B D.z) D.stable) :
    PolarizedHeight η S (faltingsHeight A) := by
  obtain ⟨g⟩ := U.has_isogeny V (typeDimension_eq η S ρ) h k
  have hs := lift U V (label_comp_injective (typeLabel_injective η S) ψ) hp
  obtain ⟨P,hP,he⟩ := PresentedPair.of_simultaneous C D U V hs g line line'
  exact ⟨ρ,L,_,_,ψ,σ,P,hσ,he,hP⟩

include ρ lift in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 3400000 in
theorem PolarizedHeight.of_principal
    (C : PrimitiveEigen A (fun i => ψ.comp (typeLabel η S i)))
    (D : PrimitiveEigen B (fun i => ψ.comp (typeLabel η S i)))
    (Λ : (L →+* ℂ) → Submodule ℤ (Fin (typeDimension η S) → ℂ))
    (U : ∀ σ, CMExponential A (fun i => ψ.comp (typeLabel η S i)) σ (Λ σ))
    (V : ∀ σ, CMExponential B (fun i => ψ.comp (typeLabel η S i)) σ
      ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule (Λ σ)))
    (σ : L →+* ℂ) (hσ : ∀ x, σ (ψ x) = η x)
    (hp : (U σ).PolarizedOver (V σ)) (h : (U σ).ExtendDiagonal (V σ))
    (k : (V σ).ExtendDiagonal (U σ))
    (hx : CyclicFrame (fun i => ψ.comp (typeLabel η S i)) (lieLattice A C.z))
    (hy : CyclicFrame (fun i => ψ.comp (typeLabel η S i)) (lieLattice B D.z))
    (px : ∃ b, Generator.Projects (lieLattice A C.z) b)
    (py : ∃ b, Generator.Projects (lieLattice B D.z) b) :
    PolarizedHeight η S (faltingsHeight A) := by
  have hi := label_comp_injective (typeLabel_injective η S) ψ
  have sm := (U σ).dimension
  have sm' := (V σ).dimension
  let X := C.hodge sm hi U
  let Y := D.hodge sm' hi V
  obtain ⟨T,_,_,_,hX,hY⟩ := Generator.global_pair _ X Y hi hx hy px py
  let φ := algebraMap L T
  have exists_lift : ∃ σ' : T →+* ℂ, σ'.comp φ = σ := by
    let := σ.toAlgebra
    let τ : T →ₐ[L] ℂ := IsAlgClosed.lift
    exact ⟨τ.toRingHom,RingHom.ext τ.commutes⟩
  obtain ⟨σ',rfl⟩ := exists_lift
  rw [← CMExponential.height_pullback U sm (T := T)]
  exact PolarizedHeight.of_lines η S ρ (φ.toRatAlgHom.comp ψ) lift
    (A := (Over.pullback (intBase L T)).obj A) (B := (Over.pullback (intBase L T)).obj B)
    (C.baseChange sm hi U φ) (D.baseChange sm' hi V φ) σ' hσ
    ((U (σ'.comp φ)).baseChange φ σ') ((V (σ'.comp φ)).baseChange φ σ')
    (hp.baseChange φ σ') (CMExponential.baseChange_diagonal φ σ' _ _ h)
    (CMExponential.baseChange_diagonal φ σ' _ _ k)
    (line_of_globalCyclic _ _ _ (X.extend T).fg hX)
    (line_of_globalCyclic _ _ _ (Y.extend T).fg hY)

end Colmez
