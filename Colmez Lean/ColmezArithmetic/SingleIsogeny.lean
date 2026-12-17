import ColmezArithmetic.ExtensionBaseDual

/-!
# Height invariance for two independent models of one CM type

Each uniformization supplies its own height datum. Local cyclicity of
the two Lie lattices gives the same index, so the CM isogeny comparison
applies without a duality relation between the two complex lattices.
-/
noncomputable section
open New New.Arakelov New.Variety NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum.Refinement
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Field L] [NumberField L]
    {n : ℕ} {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [mA : ModuleObj (𝓞 E) A] [mB : ModuleObj (𝓞 E) B]
    {e : Fin n → E →ₐ[ℚ] L} {σ₀ : L →+* ℂ}

variable {Λ Λ' : (L →+* ℂ) → Submodule ℤ (Fin n → ℂ)}
    (U : ∀ σ, CMExponential A e σ (Λ σ)) (V : ∀ σ, CMExponential B e σ (Λ' σ))

set_option maxHeartbeats 1200000 in
theorem PrimitiveEigen.height_datum (C : PrimitiveEigen A e)
    (sm : SmoothOfRelativeDimension n A.hom) (hi : Function.Injective e) :
    IsFaltingsHeight (C.hodge sm hi U).A (C.hodge sm hi U).z (C.hodge sm hi U).height := by
  let X := C.hodge sm hi U
  have h : ∀ σ, IsPeriodDatum X.A X.z σ (Matrix.diagonal (X.t σ)) (X.κ σ) := by
    intro σ
    let := (U σ).lattice
    exact (isPeriodDatum_iff_exists_on _ _).mpr ⟨(U σ).u,Λ σ,(C.metrics hi U).datum σ⟩
  exact ⟨_,X.det,X.κ,X.pos,h,X.height_eq h⟩

set_option synthInstance.maxHeartbeats 230000 in
set_option maxHeartbeats 2100000 in
theorem HodgeChart.Isogeny.height_eq {C D : HodgeChart L n} (u : HodgeChart.Isogeny C D e)
    (hi : Function.Injective e) (hd : 2 * n = Module.finrank ℚ E)
    (hc : CyclicFrame e C.lattice) (hc' : CyclicFrame e D.lattice)
    (hA : IsFaltingsHeight C.A C.z C.height) (hB : IsFaltingsHeight D.A D.z D.height) :
    D.height = C.height := by
  let := u.action
  let := u.action'
  let := u.additive
  obtain ⟨hidx,hne⟩ := HodgeChart.index_eq hi (local_integral_labels _) hc hc'
  exact IsFaltingsHeight.eq_of_cm_isogeny C.sm D.sm u.f u.hC u.hD
    (fun i => (e i).toRingHom) u.label u.label' hc.primitive hc'.primitive u.nonzero
    u.tangent u.degree_ne u.kernel u.factor hidx hne (by rwa [Fintype.card_fin]) hA hB

set_option synthInstance.maxHeartbeats 260000 in
set_option maxHeartbeats 2700000 in
theorem CMExponential.equal_height_in_charts
    (hi : Function.Injective e) (hd : 2 * n = Module.finrank ℚ E)
    (C : PrimitiveEigen A e) (D : PrimitiveEigen B e)
    (h : (U σ₀).ExtendDiagonal (V σ₀)) (k : (V σ₀).ExtendDiagonal (U σ₀)) :
    faltingsHeight A = faltingsHeight B := by
  have sm := (U σ₀).dimension
  have sm' := (V σ₀).dimension
  let X := C.hodge sm hi U
  let Y := D.hodge sm' hi V
  obtain ⟨f⟩ := (U σ₀).has_isogeny (V σ₀) hd h k
  let : ModuleObj (𝓞 E) X.A := mA
  let : ModuleObj (𝓞 E) Y.A := mB
  obtain ⟨u,_,_⟩ := IntegralIsogeny.in_chart (C := X) (D := Y) f C.chart D.chart hi
  exact (u.height_eq hi hd (C.cyclicFrame (U σ₀) sm hd) (D.cyclicFrame (V σ₀) sm' hd)
    (C.height_datum U sm hi) (D.height_datum V sm' hi)).symm

end Colmez
