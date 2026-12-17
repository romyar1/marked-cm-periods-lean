import ColmezArithmetic.ArchTransport
import Colmez.ArchVacuum

/-!
# The archimedean estimate for one actual Schur jet

The local analytic inequality is Axiom Math's two-space, per-place
estimate. We use a normalized vacuum, the actual diagonal multiplier,
and the row lengths of the Weyl diagram. No maximum over the individual
tangent lengths enters the estimate.
-/

noncomputable section
namespace Colmez.Arch

open New New.Space New.WeilData New.stdLattice NumberField Matrix Finset Fintype
open scoped Classical Real

section Rows

variable {I n n' : Type} [Fintype I] [Fintype n] [Fintype n']

def rowLengths (n' : Type) [Fintype n'] (κ : I → ℕ → ℕ) (τ : I) (i : ℕ) : ℕ :=
  diagramWeight (rankAt fun _ : I => n') κ (τ, i)

/-- A full column of source height is counted in this identity, including
when it acts by a determinant character on the source. -/
theorem rowLengths_sum {κ : I → ℕ → ℕ} {eb e : I → ℤ}
    (hκ : IsLiftWeight n n' κ eb e) (τ : I) :
    (∑ i ∈ range (card n), rowLengths n' κ τ i) =
    ∑ h ∈ range (card n'), h * κ τ h := by
  have hr (i : ℕ) : rowLengths n' κ τ i =
      ∑ h ∈ range (card n'), if i < h then κ τ h else 0 := by
    rw [rowLengths, diagramWeight_apply, ← sum_filter]
    have he : (range (card n')).filter (fun h => i < h) = Ioo i (card n') := by
      ext h
      simp [and_comm]
    rw [he]
  simp only [hr]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  by_cases hle : h ≤ card n
  · have hfilter : (range (card n)).filter (fun i => i < h) = range h := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, hfilter, sum_const, Finset.card_range, smul_eq_mul]
  · have he := (hκ.1 τ).2 h (mem_Ioo.mpr ⟨lt_of_not_ge hle, mem_range.mp hh⟩)
    simp [he]

theorem mean_schur_le {S : Type*} [Fintype S] [Nonempty S]
    {κ : I → ℕ → ℕ} {eb e : I → ℤ} (hκ : IsLiftWeight n n' κ eb e)
    (marks : Finset I) {H a E : ℕ} (u : S → I → ℝ) {v U : ℝ}
    (hH : 0 < H) (hU : 0 ≤ U)
    (hd : ∀ i, ∃ b ≤ E, (∑ h ∈ range (card n'), h * κ i h) =
      (if i ∈ marks then a else 0) + b)
    (htot : ∀ i, ∑ h ∈ range (card n'), h * κ i h ≤ H)
    (hmean : ∀ i ∈ marks, mean (fun σ => u σ i) = v)
    (hbound : ∀ i, mean (fun σ => u σ i) ≤ U) :
    mean (fun σ => 2 * schurGrowthExponentPi n n' κ H (u σ)) ≤
      marks.card * (Real.log a.factorial + a * v) +
        card I * (1 + E * (Real.log H + U)) := by
  have he (σ) : 2 * schurGrowthExponentPi n n' κ H (u σ) =
      layer (card n) H (rowLengths n' κ) (u σ) := by
    unfold schurGrowthExponentPi layer rows rowLengths
    rw [mul_div_cancel₀ _ two_ne_zero]
  simp only [he]
  apply mean_layer_le marks _ u hH hU _ _ hmean hbound
  · simp only [rowLengths_sum hκ]
    exact hd
  · simp only [rowLengths_sum hκ]
    exact htot

end Rows

section Vacuum

variable {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E']

/-- The original and transported lattices are matched by β. The
arithmetic input is the scalar of the image of the unmoved primitive
vacuum. The estimate holds simultaneously for all moves and translations. -/
theorem moved_vacuum_bound {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (hε : ε = 1) {V : Space E n ε} {V' : Space E' n ε}
    {σ : ℂ →+* ℂ} {β : 𝔸f E →+ 𝔸f E'} {Λ : 𝒮 V →ₛₗ[σ] 𝒮 V'}
    (hΛ : V.ScalesTranslationsTo V' σ β Λ)
    (hβ : ∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E' n)
    (hsurj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n, β ∘ x = y)
    (hrefl : ∀ x : n → 𝔸f E, β ∘ x ∈ stdLattice E' n → x ∈ stdLattice E n)
    {g : Gf E n} {g' : Gf E' n}
    (hg : ∀ x : n → 𝔸f E, β ∘ (g.val.val *ᵥ x) = g'.val.val *ᵥ (β ∘ x))
    {c z : ℂ} (hc : Λ (c • V.vacElem) = z • V'.vacElem)
    {a u : ℝ} (hz : ‖z‖ ≤ Real.exp u ^ card n)
    (ha : 0 < a) (hw : ∀ w : InfinitePlace E', a ≤ Real.pi * (Φ w (WeilData.j : E')).im)
    (x : n → 𝔸f E) (y : n → 𝔸 E') :
    ‖Λ (V.ϱ (finVec x) (V.ω (1, g) (c • V.vacElem))) y‖ ≤
      Real.exp (vacuum (card n) (card (InfinitePlace E') * card n) a u) := by
  subst ε
  have hr := norm_multiplierRatioTo hβ hsurj hrefl hg σ
  have hmem := V.finitePart.smul_mem c V.vacElem_mem_finitePart
  apply le_of_sq_le_sq _ (Real.exp_nonneg _)
  rw [vacuum_sq _ _ ha]
  calc
    _ = ‖z‖ ^ 2 * ‖V'.ω (1, g') V'.vacElem (y + finVec (β ∘ x))‖ ^ 2 := by
      rw [hΛ.map_rho (omega_mem_finitePart g hmem), hΛ.map_omega hβ hsurj hrefl hg hmem, hc]
      simp [hr, Heisenberg.norm_eq_one, mul_pow]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (V'.norm_omega_vac_sq_le _ _ ha hw) (sq_nonneg _) (sq_nonneg _)

/-- One upper lift. The value on the left is the actual Weyl norm of a
Schur jet of a pair-Weil translate. The right uses the exact weighted
row costs of §7 and the normalized Gaussian vacuum estimate. -/
theorem schur_edge_bound {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {ea eb : InfinitePlace E → ℤ} {χ χ' : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight χ ea ψ] [AutChar.HasWeight χ' eb ψ']
    {V' : Space E' (n' × n) (homSigns 1 1)}
    {σ : ℂ ≃+* ℂ} {e : InfinitePlace E ≃ InfinitePlace E'}
    {c s : InfinitePlace E → ℂ} {s' : InfinitePlace E' → ℂ}
    {β : 𝔸f E →+ 𝔸f E'} {Λ : 𝒮 ((stdSpace E n).hom (stdSpace E n')) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V'}
    (hΛ : ((stdSpace E n).hom (stdSpace E n')).IsJetConjugationToPi V' (σ : ℂ →+* ℂ) e s s' β Λ)
    (hβ : ∀ x ∈ stdLattice E (n' × n), β ∘ x ∈ stdLattice E' (n' × n))
    (hsurj : ∀ y ∈ stdLattice E' (n' × n), ∃ x ∈ stdLattice E (n' × n), β ∘ x = y)
    (hrefl : ∀ x : n' × n → 𝔸f E, β ∘ x ∈ stdLattice E' (n' × n) → x ∈ stdLattice E (n' × n))
    (φ : Gf E (n' × n) → Gf E' (n' × n))
    (hφ : ∀ k (x : n' × n → 𝔸f E), β ∘ (k.val.val *ᵥ x) = (φ k).val.val *ᵥ (β ∘ x))
    {c₀ z : ℂ} (hc₀ : Λ (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem) = z • V'.vacElem)
    {a ℓ : ℝ} (hz : ‖z‖ ≤ Real.exp ℓ ^ card (n' × n)) (ha : 0 < a)
    (hw : ∀ w : InfinitePlace E', a ≤ Real.pi * (Φ w (WeilData.j : E')).im)
    (r : (n' × n → 𝔸f E) →₀ ℂ) {B : ℝ} (hB : ∑ x ∈ r.support, ‖σ (r x)‖ ≤ Real.exp (B / 2))
    (g : Gf E n) (g' : Gf E n') (H : ℕ+)
    {κ : InfinitePlace E → ℕ → ℕ} {e_wt : InfinitePlace E → ℤ}
    (hκ : IsLiftWeight n n' κ eb e_wt) {M : ℝ} (hM : 0 < M)
    (hc : ∀ i, ‖σ (c i)‖ ^ 2 = M) (hs : ∀ i, s' (e i) ≠ 0)
    (ξ : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (schurJet κ
        (((stdSpace E n).hom (stdSpace E n')).jetSeriesPi (fun τ => c τ * s τ)
          (pairWeil (stdSpace E n) (stdSpace E n') χ χ' ((1, g), 1, g')
            (∑ x ∈ r.support, r x • ((stdSpace E n).hom (stdSpace E n')).finHeisenbergOp x
              (c₀ • ((stdSpace E n).hom (stdSpace E n')).vacElem)))) *ᵥ ξ))) ≤
      Real.exp (edgeCost (card (InfinitePlace E × n' × n)) H B
        (vacuum (card (n' × n)) (card (InfinitePlace E') * card (n' × n)) a ℓ)
        (layer (card n) H (rowLengths n' κ) (fun i => Real.log M + Real.log (‖s' (e i)‖ ^ 2))) / 2) *
        √(weylNormSq (σ ∘ ξ)) := by
  have hε : homSigns (1 : n → ℤˣ) (1 : n' → ℤˣ) = 1 := by ext; simp [homSigns, pairSign]
  let u := fun i => Real.log M + Real.log (‖s' (e i)‖ ^ 2)
  have hu (i) : ‖σ (c i)‖ ^ 2 * ‖s' (e i)‖ ^ 2 ≤ Real.exp (u i) := by
    have ht := norm_pos_iff.mpr (hs i)
    unfold u
    rw [hc, Real.exp_add, Real.exp_log hM, Real.exp_log (by positivity)]
  rw [← edgeCost_exp]
  exact Space.sqrt_weylNormSq_schurJet_jetSeriesPi_le_of_vacBound hΛ c₀
    (fun x k y => moved_vacuum_bound hε hΛ.scalesTranslations hβ hsurj hrefl (hφ k)
      hc₀ hz ha hw x (realVec y)) r hB g g' H hκ u hu ξ

end Vacuum

end Colmez.Arch
