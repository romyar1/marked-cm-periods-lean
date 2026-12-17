import ColmezArithmetic.SeesawRow
import ColmezArithmetic.SeesawTranspose

/-!
# Descent of the untwisted adelic periods

For an arbitrary real profile at the last outgoing period we obtain a
single scalar in front of the sum over all compact cosets. The scalar is
selected before the source, the array of transposed tests and the finite
coefficient function. Every inner period here is an actual Bessel integral.
-/

noncomputable section

open New New.Seesaw New.Grading New.Space Function MeasureTheory

namespace Colmez.Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] (R : AnalyticRow E)

section Update

variable (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i))

/-- Later coordinates do not affect an earlier incoming coefficient. -/
theorem row_update {l : ℕ} (a : GInf E (R.signs l)) (b : Gf E (R.Y l))
    (k : ℕ) (hk : k ≤ R.len) (hkl : k < l) :
    R.unfoldStageOn (update ξ l a) (update y l b) k hk = R.unfoldStageOn ξ y k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [AnalyticRow.unfoldStageOn, AnalyticRow.movedDatum, ih _ (by omega),
      update_of_ne hkl.ne, update_of_ne (by omega : k ≠ l)]

/-- On the next Bessel orbit a period is the same integral with the new
point inserted in the outer tuple. No representative has been selected. -/
theorem row_period_update (k : ℕ) (hk : k+1 ≤ R.len) (t : G E (R.signs (k+1)))
    (z : G E (R.signs (k+1)) → ℂ) :
    let Y := R.grading (k+1) hk
    (∫ r : Y.besselGroup,
      R.unfoldStage ξ y k (by omega) Y (r * t) * z (r * t) ∂Y.besselMeasure) =
      rowPeriod R (update ξ (k+1) t.1) (update y (k+1) t.2) (k+1) hk z := by
  intro Y
  unfold rowPeriod
  apply integral_congr_ae
  filter_upwards with r
  simp only [AnalyticRow.unfoldStageOn, AnalyticRow.unfoldStage, AnalyticRow.movedDatum,
    row_update R ξ y t.1 t.2 k _ (Nat.lt_succ_self _), update_of_ne (Nat.ne_of_lt k.lt_succ_self),
    update_self]
  rfl

end Update

variable (J : ∀ i, Subgroup (Gf E (R.Y i))) [∀ i, IsLevel (J i)]
    (Ω : ∀ i, Finset (Gf E (R.Y i) ⧸ J i))

omit [∀ i, IsLevel (J i)] in
/-- Send all finite points to their right-level classes. -/
def rowClasses (y : ∀ i, Gf E (R.Y i)) : ∀ i, Gf E (R.Y i) ⧸ J i :=
  fun i ↦ ↑(y i)

omit [∀ i, IsLevel (J i)] in
theorem rowClasses_update (y : ∀ i, Gf E (R.Y i)) (j : ℕ) (t : Gf E (R.Y j)) :
    rowClasses R J (update y j t) = update (rowClasses R J y) j ↑t :=
  funext (apply_update (fun i ↦ QuotientGroup.mk (s := J i)) y j t)

/-- Descent from the terminal integral to any stage. The upper grading
is supplied separately because the last arrow is omitted from the row
of the support argument. Only the initial finite coordinate is constrained. -/
theorem adelic_descent
    (hΩ : ∀ i, 0 < i → i ≤ R.len → ∀ g : Gf E (R.Y i),
      (g : Gf E (R.Y i) ⧸ J i) ∈ Ω i ↔ g ∈ stdLevel E (R.Y i))
    {X : Type} [Fintype X] [DecidableEq X]
    (Ytop : Grading (R.space (R.len+1)) R.N X (R.len - (R.len+1)))
    (aTop : (∀ i, GInf E (R.signs i)) → ℂ)
    (n k : ℕ) (hkn : k+n = R.len) :
    ∃ a : (∀ i, GInf E (R.signs i)) → ℂ,
      ∀ (W : (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ)
        (_hW : (R.grading 0 (Nat.zero_le _)).IsEquivariant W)
        (_hs : (withSource R W).Bounded)
        (z : ∀ i, G E (R.signs i) → ℂ)
        (_hz : ∀ i ≤ R.len, (R.space (i+1)).IsAutomorphic (z (i+1)))
        (_hr : ∀ i ≤ R.len, (R.space (i+1)).IsRapid (z (i+1)))
        (_htr : ∀ i ≤ R.len, IsTransposeStep R i (stdLevelIndex (J i)) (z i) (z (i+1)))
        (b : (∀ i, Gf E (R.Y i) ⧸ J i) → ℂ)
        (_htop : ∀ ξ y, (∫ g, (withSource R W).unfoldStage ξ y R.len le_rfl Ytop g *
          z (R.len+1) g ∂Ytop.ratBessel.quotMeasure) = aTop ξ * b (rowClasses R J y))
        (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i)),
      y 0 ∈ stdLevel E (R.Y 0) →
      rowPeriod (withSource R W) ξ y k (by change k ≤ R.len; omega) (z k) =
        (stdLevelIndex (J k) : ℂ) * (a ξ * cutSum Ω b (List.range' (k+1) n) (rowClasses R J y)) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero] at hkn
    subst k
    refine ⟨aTop, ?_⟩
    intro W hW _ z hz hr htr b htop ξ y _
    have he := (row_one_step (withSource R W) ξ y hW R.len le_rfl Ytop _
      (htr R.len le_rfl) (hz R.len le_rfl) (hr R.len le_rfl)).2
    exact he.trans (congrArg (_ * ·) (htop ξ y))
  | succ n ih =>
    have hk : k+1 ≤ R.len := by omega
    obtain ⟨a, ha⟩ := ih (k+1) (by omega)
    let Y := R.grading (k+1) hk
    have hκ (ξ : ∀ i, GInf E (R.signs i)) :=
      unfolded_coset_sum (R.grading k (by omega)) Y (fun u ↦ a (update ξ (k+1) u))
    refine ⟨fun ξ ↦ (hκ ξ).choose, ?_⟩
    intro W hW hs z hz hr htr b htop ξ y hy
    let S := withSource R W
    have hk' : k ≤ S.len := by change k ≤ R.len; omega
    have he := (row_one_step S ξ y hW k hk' Y _ (htr k hk') (hz k hk') (hr k hk')).2
    rw [he, List.range'_succ, cutSum]
    apply congrArg ((stdLevelIndex (J k) : ℂ) * ·)
    have hw := row_equivariant S ξ y hW k hk'
    refine (hκ ξ).choose_spec (hΩ (k+1) (by omega) hk) (R.char k) (R.movedDatum ξ y k)
      hw (hz k hk') (hr k hk') (k+1) (hs ξ y hy k hk)
      (fun t ↦ cutSum Ω b (List.range' (k+1+1) n) (update (rowClasses R J y) (k+1) t)) ?_
    intro t _
    have hi := ha W hW hs z hz hr htr b htop (update ξ (k+1) t.1) (update y (k+1) t.2)
      (by rwa [update_of_ne (by omega : 0 ≠ k+1)])
    rw [rowClasses_update] at hi
    exact (row_period_update S ξ y k hk t (z (k+1))).trans hi

open scoped InnerProductSpace

/-- The vector-valued cut identity. Only the lower pairing at zero and
the unrestricted terminal pairing remain as boundary values. The odd
intermediate stages are handled by the same recursion as the even ones. -/
theorem adelic_cut_identity {V H D : Type*}
    [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup D] [Module ℂ D]
    (hΩ : ∀ i, 0 < i → i ≤ R.len → ∀ g : Gf E (R.Y i),
      (g : Gf E (R.Y i) ⧸ J i) ∈ Ω i ↔ g ∈ stdLevel E (R.Y i))
    {X : Type} [Fintype X] [DecidableEq X]
    (Ytop : Grading (R.space (R.len+1)) R.N X (R.len - (R.len+1)))
    (aTop : (∀ i, GInf E (R.signs i)) → ℂ) (P : Submodule ℂ V)
    (src : V → (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ)
    (hw : ∀ φ, (R.grading 0 (Nat.zero_le _)).IsEquivariant (src φ))
    (hs : ∀ φ ∈ P, (withSource R (src φ)).Bounded)
    (z : H → ∀ i, G E (R.signs i) → ℂ)
    (hz : ∀ x i, i ≤ R.len → (R.space (i+1)).IsAutomorphic (z x (i+1)))
    (hr : ∀ x i, i ≤ R.len → (R.space (i+1)).IsRapid (z x (i+1)))
    (htr : ∀ x i, i ≤ R.len →
      IsTransposeStep R i (stdLevelIndex (J i)) (z x i) (z x (i+1)))
    (d : (∀ i, Gf E (R.Y i) ⧸ J i) → D) (eval : D →ₗ[ℂ] V →ₗ[ℂ] H)
    (htop : ∀ ξ y φ x, (∫ g, (withSource R (src φ)).unfoldStage ξ y R.len le_rfl Ytop g *
      z x (R.len+1) g ∂Ytop.ratBessel.quotMeasure) =
        aTop ξ * ⟪x, eval (d (rowClasses R J y)) φ⟫_ℂ)
    (ξ₀ : ∀ i, GInf E (R.signs i)) (y₀ : ∀ i, Gf E (R.Y i))
    (hy : y₀ 0 ∈ stdLevel E (R.Y 0)) (L : V →ₗ[ℂ] H)
    (hzero : ∀ φ ∈ P, ∀ x, ⟪x, L φ⟫_ℂ =
      rowPeriod (withSource R (src φ)) ξ₀ y₀ 0 (Nat.zero_le _) (z x 0)) :
    ∃ c : ℂ, ∀ φ ∈ P,
      L φ = c • eval (cutSum Ω d (List.range' 1 R.len) (rowClasses R J y₀)) φ := by
  obtain ⟨a, ha⟩ := adelic_descent R J Ω hΩ Ytop aTop R.len 0 (Nat.zero_add _)
  refine ⟨(stdLevelIndex (J 0) : ℂ) * a ξ₀, ?_⟩
  intro φ hφ
  apply ext_inner_left ℂ
  intro x
  let b := fun y ↦ ⟪x, eval (d y) φ⟫_ℂ
  have he := ha (src φ) (hw φ) (hs φ hφ) (z x) (hz x) (hr x) (htr x) b
    (fun ξ y ↦ htop ξ y φ x) ξ₀ y₀ hy
  have hsum (l : List ℕ) (y : ∀ i, Gf E (R.Y i) ⧸ J i) :
      cutSum Ω b l y = ⟪x, eval (cutSum Ω d l y) φ⟫_ℂ := by
    induction l generalizing y with
    | nil => rfl
    | cons i l ih =>
      rw [cutSum, cutSum, map_sum, LinearMap.sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ ih _
  rw [hzero φ hφ, he, hsum, inner_smul_right, mul_assoc]


/-- The integral comparison for forward and swapped arrows. The tests
are forms of the swapped types. Their analytic properties, the transpose
integrals and the transport of the initial pairing are consequences of
the two arrow laws. -/
theorem form_cut_comparison
    (hΩ : ∀ i, 0 < i → i ≤ R.len → ∀ g : Gf E (R.Y i),
      (g : Gf E (R.Y i) ⧸ J i) ∈ Ω i ↔ g ∈ stdLevel E (R.Y i))
    {X : Type} [Fintype X] [DecidableEq X]
    (Ytop : Grading (R.space (R.len+1)) R.N X (R.len - (R.len+1)))
    (aTop : (∀ i, GInf E (R.signs i)) → ℂ) (ξ₀ : ∀ i, GInf E (R.signs i))
    (y₀ : ∀ i, Gf E (R.Y i)) (hy : y₀ 0 ∈ stdLevel E (R.Y 0))
    (e e₀ : ∀ i, GInf E (R.signs i) → ℂ)
    (hu : ∀ i < R.len+1, IsArrow (rowKernel R.space R.char i) (e i) (e (i+1)) (R.datum i))
    (hd : ∀ i < R.len+1, IsArrow (rowKernel R.space R.char i).swap
      (e₀ (i+1)) (e₀ i) (R.datum i))
    (hfix : ∀ u ∈ J 0, twistedPairWeil (R.char 0) ((1, u), 1) (R.datum 0) = R.datum 0) :
    ∃ c : ℂ, ∀ x : (R.space (R.len+1)).Form (e₀ (R.len+1)),
      ∃ z₀ : (R.space 0).Form (e₀ 0), HasLevel z₀ (J 0) ∧
      ∀ (W : (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ)
      (_hw : (R.grading 0 (Nat.zero_le _)).IsEquivariant W)
      (_hs : (withSource R W).Bounded) (f₀ : (R.space 0).Form (e 0))
      (b : (∀ i, Gf E (R.Y i) ⧸ J i) → ℂ)
      (_hzero : (∫ g, z₀ g * f₀ g ∂(R.space 0).quotMeasure) =
        rowPeriod (withSource R W) ξ₀ y₀ 0 (Nat.zero_le _) z₀)
      (_htop : ∀ ξ y, (∫ g, (withSource R W).unfoldStage ξ y R.len le_rfl Ytop g *
        x g ∂Ytop.ratBessel.quotMeasure) = aTop ξ * b (rowClasses R J y)),
      (∫ g, x g * forwardForms R.space R.char R.datum (fun i ↦ stdLevelIndex (J i))
        e f₀ (R.len+1) g ∂(R.space (R.len+1)).quotMeasure) =
        c * cutSum Ω b (List.range' 1 R.len) (rowClasses R J y₀) := by
  obtain ⟨a, ha⟩ := adelic_descent R J Ω hΩ Ytop aTop R.len 0 (Nat.zero_add _)
  refine ⟨(stdLevelIndex (J 0) : ℂ) * a ξ₀, ?_⟩
  intro x
  let I := fun i ↦ (stdLevelIndex (J i) : ℂ)
  obtain ⟨z, hm, hz, ht⟩ := terminal_test R.space R.char R.datum I e e₀ hu hd x
  refine ⟨z 0, transposed_hasLevel R.space R.char R.datum I 0 (J 0) hfix
    (z 0) (z 1) (hz 0 (Nat.zero_lt_succ _)).2.2, ?_⟩
  intro W hw hs f₀ b hzero htop
  have he := ha W hw hs (fun i ↦ (z i).val)
    (fun i hi ↦ (hz i (Nat.lt_succ_of_le hi)).1)
    (fun i hi ↦ (hz i (Nat.lt_succ_of_le hi)).2.1)
    (fun i hi ↦ (hz i (Nat.lt_succ_of_le hi)).2.2) b
    (fun ξ y ↦ by rw [hm]; exact htop ξ y) ξ₀ y₀ hy
  rw [ht f₀, hzero, mul_assoc]
  exact he

/-- Equation (cut-sum) for the actual normalized forward chain. The
initial pairing is needed only at level `J 0`. The terminal test runs
through the full space of forms, so Petersson positivity gives equality
of forms at all finite levels. -/
theorem form_cut_identity {V D : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup D] [Module ℂ D]
    (hΩ : ∀ i, 0 < i → i ≤ R.len → ∀ g : Gf E (R.Y i),
      (g : Gf E (R.Y i) ⧸ J i) ∈ Ω i ↔ g ∈ stdLevel E (R.Y i))
    {X : Type} [Fintype X] [DecidableEq X]
    (Ytop : Grading (R.space (R.len+1)) R.N X (R.len - (R.len+1)))
    (aTop : (∀ i, GInf E (R.signs i)) → ℂ) (ξ₀ : ∀ i, GInf E (R.signs i))
    (y₀ : ∀ i, Gf E (R.Y i)) (hy : y₀ 0 ∈ stdLevel E (R.Y 0))
    (e : ∀ i, GInf E (R.signs i) → ℂ)
    (hu : ∀ i < R.len+1, IsArrow (rowKernel R.space R.char i) (e i) (e (i+1)) (R.datum i))
    (hd : ∀ i < R.len+1, IsArrow (rowKernel R.space R.char i).swap
      (star (e (i+1))) (star (e i)) (R.datum i))
    (hfix : ∀ u ∈ J 0, twistedPairWeil (R.char 0) ((1, u), 1) (R.datum 0) = R.datum 0)
    (P : Submodule ℂ V) (B : V →ₗ[ℂ] (R.space 0).Form (e 0))
    (src : V → (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ)
    (hw : ∀ φ, (R.grading 0 (Nat.zero_le _)).IsEquivariant (src φ))
    (hs : ∀ φ ∈ P, (withSource R (src φ)).Bounded)
    (d : (∀ i, Gf E (R.Y i) ⧸ J i) → D)
    (eval : D →ₗ[ℂ] V →ₗ[ℂ] (R.space (R.len+1)).Form (e (R.len+1)))
    (hzero : ∀ φ ∈ P, ∀ z₀ : (R.space 0).Form (star (e 0)), HasLevel z₀ (J 0) →
      (∫ g, z₀ g * B φ g ∂(R.space 0).quotMeasure) =
        rowPeriod (withSource R (src φ)) ξ₀ y₀ 0 (Nat.zero_le _) z₀)
    (htop : ∀ ξ y φ (x : (R.space (R.len+1)).Form (e (R.len+1))),
      (∫ g, (withSource R (src φ)).unfoldStage ξ y R.len le_rfl Ytop g *
        star (x g) ∂Ytop.ratBessel.quotMeasure) = aTop ξ * ⟪x, eval (d (rowClasses R J y)) φ⟫_ℂ) :
    ∃ c : ℂ, ∀ φ ∈ P,
      forwardForms R.space R.char R.datum (fun i ↦ stdLevelIndex (J i)) e (B φ) (R.len+1) =
        c • eval (cutSum Ω d (List.range' 1 R.len) (rowClasses R J y₀)) φ := by
  obtain ⟨c, hc⟩ := form_cut_comparison R J Ω hΩ Ytop aTop ξ₀ y₀ hy e (fun i ↦ star (e i))
    hu hd hfix
  refine ⟨c, ?_⟩
  intro φ hφ
  apply ext_inner_left ℂ
  intro x
  obtain ⟨z₀, hz₀, he⟩ := hc (conjForm rfl x)
  let b := fun y ↦ ⟪x, eval (d y) φ⟫_ℂ
  have hsum (l : List ℕ) (y : ∀ i, Gf E (R.Y i) ⧸ J i) :
      cutSum Ω b l y = ⟪x, eval (cutSum Ω d l y) φ⟫_ℂ := by
    induction l generalizing y with
    | nil => rfl
    | cons i l ih =>
      rw [cutSum, cutSum, map_sum, LinearMap.sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ ih _
  rw [inner_smul_right, ← hsum]
  exact he (src φ) (hw φ) (hs φ hφ) (B φ) b (hzero φ hφ z₀ hz₀) (fun ξ y ↦ htop ξ y φ x)

end Colmez.Seesaw
