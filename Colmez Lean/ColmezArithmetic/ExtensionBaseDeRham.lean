import ColmezArithmetic.ExtensionBaseLine

/-!
# Extension of the global de Rham line on a primitive chart

The coefficient algebra is the tensor product with the CM integers.
Its square for a field extension is a pushout, so the extended line is
invertible over exactly the coefficient algebra of the new chart.
-/
noncomputable section
open New New.Colmez NumberField Module SharedLean.CM TensorProduct
open scoped Classical TensorProduct
namespace Colmez.HodgeChart
variable {E L T : Type} [Field E] [NumberField E] [Field L] [NumberField L]
  [Field T] [NumberField T] [Algebra L T] {n : ℕ}
  (C : HodgeChart L n) (φ : L →ₐ[ℚ] T) (hφ : φ.toRingHom = algebraMap L T)
  {e : Fin n → E →ₐ[ℚ] L} {hs : StableLie e C.lattice}

include hφ in
set_option synthInstance.maxHeartbeats 220000 in
set_option maxHeartbeats 2000000 in
theorem extend_line (h : DeRhamLine e C.lattice hs)
    (hs' : StableLie (fun i => φ.comp (e i)) (C.extend T).lattice) :
    DeRhamLine _ (C.extend T).lattice hs' := by
  have : Module.Finite (𝓞 L) C.lattice := Module.Finite.iff_fg.mpr C.fg
  have : Module.FinitePresentation (𝓞 L) C.lattice := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 L) C.lattice := Module.Flat.projective_of_finitePresentation
  obtain ⟨H,hH,hR,hD,hT,hI,f,hf,ht,he⟩ := h
  let D := DeRhamFiber E (𝓞 L)
  let B := DeRhamFiber E (𝓞 T)
  let δ : D →ₐ[𝓞 L] B := Algebra.TensorProduct.map (Algebra.ofId (𝓞 L) (𝓞 T))
    (AlgHom.id ℤ (𝓞 E))
  let : Algebra D B := δ.toAlgebra
  have : IsScalarTower (𝓞 L) D B := IsScalarTower.of_algebraMap_eq fun x => (δ.commutes x).symm
  have : Algebra.IsPushout (𝓞 L) (𝓞 T) D B := ⟨extendDeRham_baseChange E (𝓞 L) (𝓞 T)⟩
  let t := latticeAction (fun i => integralLabel (e i)) C.lattice hs
  let t' := latticeAction (fun i => integralLabel (φ.comp (e i))) (C.extend T).lattice hs'
  have hj := C.lattice_baseChange T
  have hu (a : 𝓞 E) (x) : t' a (C.latticeMap T x) = C.latticeMap T (t a x) := by
    refine Subtype.ext (funext fun i => ?_)
    change φ (e i a) * algebraMap L T (x.val i) = algebraMap L T (e i a * x.val i)
    rw [map_mul,show φ (e i a) = algebraMap L T (e i a) from DFunLike.congr_fun hφ _]
  have hb (a : 𝓞 E) :
      algebraMap D B ((1 : 𝓞 L) ⊗ₜ[ℤ] a) = (1 : 𝓞 T) ⊗ₜ[ℤ] a := by
    change (algebraMap (𝓞 L) (𝓞 T) 1) ⊗ₜ[ℤ] a = _
    rw [map_one]
  obtain ⟨F,hF,hq,ha⟩ := extend_invertible B (D := D) (projective_dual_baseChange hj)
    f hf ht (fun a => (t a).dualMap) (fun a => (t' a).dualMap)
    (fun a => (1 : 𝓞 L) ⊗ₜ[ℤ] a) (fun a => (1 : 𝓞 T) ⊗ₜ[ℤ] a)
    (fun a => extend_dual hj (t a) (t' a) (hu a)) hb he
  exact ⟨B ⊗[D] H,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    F,hF,hq,ha⟩

end Colmez.HodgeChart
