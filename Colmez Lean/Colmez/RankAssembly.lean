import Colmez.SeesawComparison

/-!
# Assembly of the rank argument from the local inputs in §§4–6

This theorem works at a fixed level. Its assumptions exhibit the remaining
automorphic inputs: the free coordinate identifications, the unrestricted
short-column theorem, the normalized second moment and unfolding law, the
first stable lifts, the adjoint and exchange identities, and the seesaw
identity on the simultaneous source.
-/

noncomputable section

open scoped InnerProductSpace
open Module Submodule
open Colmez.TraceKernel Colmez.RankSource Colmez.RankBessel Colmez.RankChain

namespace Colmez

variable {V W X Z A ι I G : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X] [Fintype I]
    {Y : ℕ → ℕ → Type*} [∀ i l, NormedAddCommGroup (Y i l)]
    [∀ i l, InnerProductSpace ℂ (Y i l)] [FiniteDimensional ℂ (Y 0 0)]

/-- The rank conclusion on `V_src` with witnesses of the asserted size.
No kernel, rank, or injectivity assumption on a composite is used. In the
application `n = N - 1`, and `s` consists of the places over `π_N`. -/
theorem rank_from_local_inputs {n m : ℕ} (hn : 0 < n)
    (T : ι → Module.End ℂ V) (s : Finset ι)
    (hT : ∀ i, T i ^ n = 1) (hc : ∀ i j, Commute (T i) (T j))
    (coords : ι → V ≃ₗ[ℂ] (Fin n → W))
    (hcoords : ∀ i ∈ s, ∀ x j, coords i x j = coords i ((T i ^ j.val) x) ⟨0, hn⟩)
    (gauges : Gauges V A) (hp : ∀ i, gauges.preserves (T i)) (D₀ k H : ℕ)
    (hspan : span ℂ (gauges.short (shortBound D₀ s.card k H)) = ⊤)
    (b : ℝ) (P₀ : X →ₗ[ℂ] Y 0 0) (basis : OrthonormalBasis I ℂ X)
    (R : G → Module.End ℂ (Y 0 0)) (r : G → Module.End ℂ X)
    (subgroup neighborhood : Finset G) (hne : subgroup.Nonempty) (hsub : subgroup ⊆ neighborhood)
    (hu : ∀ g ∈ subgroup, ∃ u : X ≃ₗᵢ[ℂ] X, ∀ x, r g x = u x)
    (htr : ∀ g ∈ subgroup, ∀ x, LinearMap.adjoint P₀ (R g (P₀ x)) =
      LinearMap.adjoint P₀ (P₀ (r g x)))
    (hm : ∑ g ∈ neighborhood, ∑ i,
        ‖LinearMap.adjoint P₀ (R g (P₀ (basis i))) - r g (basis i)‖ ^ 2 ≤
        subgroup.card * (b⁻¹ ^ 12 * finrank ℂ V))
    (T₀ : V ≃ₗ[ℂ] X) (B : V →ₗ[ℂ] Y 0 0) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hunfold : ∀ x, B x = c₀ • P₀ (T₀ x))
    (S : ∀ i, Submodule ℂ (Y i 0)) (hB : ∀ x ∈ source n T s, B x ∈ S 0)
    (U : ∀ i l, Y i l →ₗ[ℂ] Y i (l + 1)) (D : ∀ i l, Y i (l + 1) →ₗ[ℂ] Y (i + 1) l)
    (opp : ∀ i, Y i 0 → Y (i + 1) 0)
    (hfirst : ∀ i, i < m → Set.InjOn (U i 0) (S i))
    (hadj : ∀ i, i < m → ∀ x y, ⟪x, U i 0 y⟫_ℂ = ⟪D i 0 x, opp i y⟫_ℂ)
    (hlevel : ∀ i, i < m → ∀ y ∈ S i, D i 0 (U i 0 y) ∈ S (i + 1))
    (hexch : ∀ i l, i + l + 2 ≤ m → ∃ a b : ℂ, a ≠ 0 ∧ ∀ x,
      a • U (i + 1) l (D i l x) = b • D i (l + 1) (U i (l + 1) x))
    (w : ℕ → ℂ) (hw : ∀ l < m, w l ≠ 0) (e : Y 0 m ≃ₗ[ℂ] Z)
    (C : V →ₗ[ℂ] Z) {c : ℂ} (hpos : 0 < (1 - (s.card : ℝ) / n - b⁻¹ ^ 12) * finrank ℂ V)
    (hss : ∀ x ∈ source n T s, e (weighted U w 0 m (B x)) = c • C x) :
    let P := source n T s
    let d := finrank ℂ (P.map C)
    (finrank ℂ P : ℝ) - b⁻¹ ^ 12 * finrank ℂ V ≤ d ∧
    (1 - (s.card : ℝ) / n - b⁻¹ ^ 12) * finrank ℂ V ≤
      (finrank ℂ P : ℝ) - b⁻¹ ^ 12 * finrank ℂ V ∧
    ∃ x : Fin d → V,
      (∀ i, x i ∈ P ∧ x i ∈ gauges.integral ∧
        ∀ a, gauges.size a (x i) ^ 2 ≤ 4 ^ s.card * shortBound D₀ s.card k H) ∧
      LinearIndependent ℂ (fun i ↦ C (x i)) := by
  have hs := kernel_le_of_second_moment P₀ basis R r subgroup neighborhood hne hsub hu htr hm
  have hb := bessel_kernel P₀ T₀ B hc₀ hunfold hs
  have hf := forward_injective U D S (exchanges_of_orders U D hexch) hlevel
    (fun i hi ↦ first_descent _ _ _ (opp i) (hfirst i hi) (hadj i hi))
    (i := 0) (s := m) (by omega)
  have hΘ := weighted_injective U w hw (S 0) hf e
  have hfix (i : ι) (hi : i ∈ s) := fixed_dimension hn (T i) (coords i) (hcoords i hi)
  let Θ := e.toLinearMap.comp (weighted U w 0 m)
  have hlower := Seesaw.lower_nonzero hn T s hT hfix B Θ (S 0) hB hΘ b hb hpos
  have hcs := Seesaw.scalar_ne_zero (source n T s) (Θ.comp B) C hlower (c := c) hss
  exact rank_and_short_images hn T s hT hc
    hfix
    gauges hp D₀ k H hspan B _ C _ b hb hB hΘ hcs hss

end Colmez
