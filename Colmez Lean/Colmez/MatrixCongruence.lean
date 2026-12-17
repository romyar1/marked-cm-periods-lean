import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-!
# The matrix congruence in §8

The local algebra in `lem:matrix` takes place in the ring of jets through total
degree `H`. The coefficient field may be arbitrary, and its integral elements are
specified by a subring. The hypotheses on the one-variable factors are the
outputs of the preceding cube and adjunction argument. The geometric comparison
for a translated theta section is kept separate from the algebra.
-/

noncomputable section

open Finset

namespace Colmez.MatrixCongruence

section Algebra

variable {J : Type*} [CommRing J] (S : Subring J)

/-- A normalized square root in a nilpotent thickening is integral if the square
is integral and 2 is invertible in the integral subring. The successive
approximations use only the inverse of 2, even in positive characteristic. -/
theorem normalized_sqrt_mem {x b : J} (hb : b ∈ S) (htwo : 2 * b = 1)
    (hn : IsNilpotent (x - 1)) (hs : x ^ 2 ∈ S) : x ∈ S := by
  have approx (n : ℕ) : ∃ y ∈ S, (x - 1) ^ (n + 1) ∣ x - y := by
    induction n with
    | zero => exact ⟨1, S.one_mem, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, hxy⟩ := ih
      refine ⟨y + b * (x ^ 2 - y ^ 2), S.add_mem hy
        (S.mul_mem hb (S.sub_mem hs (S.pow_mem hy 2))), ?_⟩
      have h1 : x - 1 ∣ x - y :=
        dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hxy
      have h2 : x - 1 ∣ (x - y) - 2 * (x - 1) :=
        dvd_sub h1 (dvd_mul_left _ _)
      rw [show x - (y + b * (x ^ 2 - y ^ 2)) =
          (x - y) * ((x - y) - 2 * (x - 1)) * b by
            calc
              _ = (2 * b) * (x - y) - b * (x ^ 2 - y ^ 2) := by rw [htwo]; ring
              _ = _ := by ring, pow_succ (x - 1) (n + 1)]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hxy h2) _
  obtain ⟨n, hn⟩ := hn
  obtain ⟨y, hy, hd⟩ := approx n
  rw [pow_succ, hn, zero_mul, zero_dvd_iff, sub_eq_zero] at hd
  exact hd.symm ▸ hy

/-- A one-sided comparison suffices throughout. The actual integral units from
the cube identity give such a comparison in either direction. -/
def Compared (x y : J) : Prop := ∃ u ∈ S, x = u * y

variable {S}

lemma Compared.trans {x y z : J} (hx : Compared S x y) (hy : Compared S y z) :
    Compared S x z := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u * v, S.mul_mem hu hv, (mul_assoc ..).symm⟩

lemma Compared.mul {x y z w : J} (hx : Compared S x y) (hz : Compared S z w) :
    Compared S (x * z) (y * w) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hz
  exact ⟨u * v, S.mul_mem hu hv, by ring⟩

lemma Compared.mem {x y : J} (h : Compared S x y) (hy : y ∈ S) : x ∈ S := by
  obtain ⟨u, hu, rfl⟩ := h
  exact S.mul_mem hu hy

lemma compared_prod {ι : Type*} (t : Finset ι) {x y : ι → J}
    (h : ∀ i ∈ t, Compared S (x i) (y i)) :
    Compared S (∏ i ∈ t, x i) (∏ i ∈ t, y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, by simp⟩
  | @insert i t hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- Evaluation of the truncation of a one-variable factor at a jet. -/
def evaluate (H : ℕ) (a : ℕ → J) (x : J) : J := ∑ n ∈ range (H + 1), a n * x ^ n

lemma evaluate_zero {a : ℕ → J} (H : ℕ) (h : a 0 = 1) : evaluate H a 0 = 1 := by
  unfold evaluate
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos H))]
  · simp [h]
  · intro n _ hn
    simp [zero_pow hn]

/-- If the coefficients of the rescaled series `F(pT)` are integral, the factor
is integral on every jet divisible by `p` in the integral subring. -/
theorem evaluate_mem_of_scaled {H : ℕ} {a : ℕ → J} {p x : J}
    (hscale : ∀ n ≤ H, a n * p ^ n ∈ S) (hx : ∃ y ∈ S, x = p * y) :
    evaluate H a x ∈ S := by
  obtain ⟨y, hy, rfl⟩ := hx
  apply S.sum_mem
  intro n hn
  rw [mul_pow, ← mul_assoc]
  exact S.mul_mem (hscale n (Nat.lt_succ_iff.mp (mem_range.mp hn))) (S.pow_mem hy n)

/-- The additivity comparison on nilpotent integral arguments extends to an
arbitrary finite collection of cells, including the empty collection. -/
theorem compared_evaluate_sum {ι : Type*} {H : ℕ} {a : ℕ → J}
    (h0 : a 0 = 1)
    (hadd : ∀ x ∈ S, x ∈ nilradical J → ∀ y ∈ S, y ∈ nilradical J →
      Compared S (evaluate H a x * evaluate H a y) (evaluate H a (x + y)))
    (t : Finset ι) (z : ι → J) (hz : ∀ i ∈ t, z i ∈ S)
    (hn : ∀ i ∈ t, z i ∈ nilradical J) :
    Compared S (∏ i ∈ t, evaluate H a (z i)) (evaluate H a (∑ i ∈ t, z i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, by simp [evaluate_zero H h0]⟩
  | @insert i t hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hzt : ∀ j ∈ t, z j ∈ S := fun j hj ↦ hz j (mem_insert_of_mem hj)
    have hnt : ∀ j ∈ t, z j ∈ nilradical J := fun j hj ↦ hn j (mem_insert_of_mem hj)
    have hself : Compared S (evaluate H a (z i)) (evaluate H a (z i)) :=
      ⟨1, S.one_mem, by simp⟩
    exact (hself.mul (ih hzt hnt)).trans (hadd _ (hz i (mem_insert_self ..))
      (hn i (mem_insert_self ..)) _ (S.sum_mem hzt) ((nilradical J).sum_mem hnt))

end Algebra

section Jets

open MvPowerSeries

/-- Jets through degree `H` retain exactly the monomials of degree at most `H`. -/
abbrev Jet (σ K : Type*) [CommRing K] (H : ℕ) :=
  MvPolynomial σ K ⧸ MvPolynomial.idealOfVars σ K ^ (H + 1)

variable {σ K : Type*} [Finite σ] [CommRing K]

def jet (H : ℕ) : MvPowerSeries σ K →+* Jet σ K H :=
  (truncTotalAlgHom σ K (H + 1)).toRingHom

def integralJets (σ : Type*) [Finite σ] (O : Subring K) (H : ℕ) : Subring (Jet σ K H) :=
  ((jet H).comp (MvPowerSeries.map O.subtype)).range

def IntegralThrough (O : Subring K) (H : ℕ) (f : MvPowerSeries σ K) : Prop :=
  ∀ d : σ →₀ ℕ, d.degree ≤ H → coeff d f ∈ O

lemma jet_eq_iff {H : ℕ} {f g : MvPowerSeries σ K} :
    jet H f = jet H g ↔ ∀ d : σ →₀ ℕ, d.degree ≤ H → coeff d f = coeff d g := by
  change Ideal.Quotient.mk (MvPolynomial.idealOfVars σ K ^ (H + 1)) (truncTotal (H + 1) f) =
    Ideal.Quotient.mk _ (truncTotal (H + 1) g) ↔ _
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h d hd
    have hd' := Nat.lt_succ_of_le hd
    simpa only [MvPolynomial.coeff_sub, coeff_truncTotal _ hd', sub_eq_zero] using h d hd'
  · intro h d hd
    rw [MvPolynomial.coeff_sub, coeff_truncTotal _ hd, coeff_truncTotal _ hd,
      sub_eq_zero, h d (Nat.le_of_lt_succ hd)]

/-- The congruence is coefficientwise in the full principal ideal `pO`. No
reduction modulo the maximal ideal or passage to a reduced quotient occurs. -/
theorem jet_divisible_iff {O : Subring K} {H : ℕ} {p : K} {f : MvPowerSeries σ K} :
    (∃ y ∈ integralJets σ O H, jet H f = jet H (C p) * y) ↔
      ∀ d : σ →₀ ℕ, d.degree ≤ H → ∃ r ∈ O, coeff d f = p * r := by
  classical
  constructor
  · rintro ⟨y, ⟨g, rfl⟩, h⟩ d hd
    change jet H f = jet H (C p) * jet H (MvPowerSeries.map O.subtype g) at h
    rw [← map_mul, jet_eq_iff] at h
    refine ⟨_, (coeff d g).property, ?_⟩
    rw [h d hd, coeff_C_mul, coeff_map]
    rfl
  · intro h
    have ex (d : σ →₀ ℕ) : ∃ r : O, d.degree ≤ H → coeff d f = p * (r : K) := by
      by_cases hd : d.degree ≤ H
      · obtain ⟨r, hr, e⟩ := h d hd
        exact ⟨⟨r, hr⟩, fun _ ↦ e⟩
      · exact ⟨0, fun hd' ↦ (hd hd').elim⟩
    let g : MvPowerSeries σ O := fun d ↦ (ex d).choose
    refine ⟨jet H (MvPowerSeries.map O.subtype g), ⟨g, rfl⟩, ?_⟩
    rw [← map_mul, jet_eq_iff]
    intro d hd
    rw [coeff_C_mul, coeff_map]
    exact (ex d).choose_spec hd

lemma jet_mem_iff {O : Subring K} {H : ℕ} {f : MvPowerSeries σ K} :
    jet H f ∈ integralJets σ O H ↔ IntegralThrough O H f := by
  simpa [IntegralThrough] using (jet_divisible_iff (O := O) (H := H) (p := 1) (f := f))

lemma jet_C_mem {O : Subring K} {H : ℕ} {r : K} (hr : r ∈ O) :
    jet H (C r) ∈ integralJets σ O H := by
  refine ⟨C ⟨r, hr⟩, ?_⟩
  rw [RingHom.comp_apply, map_C]
  rfl

lemma jet_nilpotent {H : ℕ} {f : MvPowerSeries σ K} (hf : constantCoeff f = 0) :
    IsNilpotent (jet H f) := by
  refine ⟨H + 1, ?_⟩
  rw [← map_pow, ← map_zero (jet H), jet_eq_iff]
  intro d hd
  rw [map_zero]
  exact coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by simp [hf]) (by omega)

lemma jet_prod_normalized {ι : Type*} [Fintype ι] {H : ℕ}
    {U : ι → MvPowerSeries σ K} (hU : ∀ i, constantCoeff (U i) = 1) :
    IsNilpotent (jet H (∏ i, U i) - 1) := by
  rw [← map_one (jet H), ← map_sub]
  apply jet_nilpotent
  simp [map_prod, hU]

end Jets

section Frame

open MvPowerSeries

variable {σ K ι E : Type*} [Finite σ] [CommRing K] [Fintype ι] [Fintype E]

/-- The exit monomial in a single cell. An exit records its source, its target
and the corresponding Frobenius power. Neither the source nor the target has
to be distinct from the other. -/
def cellTerm (p h : ℕ) (x y : MvPowerSeries σ K) : MvPowerSeries σ K := x ^ p ^ h * y

/-- `ι` indexes matrix cells, e.g. a pair of row and column indices. -/
def gamma (p h : ℕ) (x y : ι → MvPowerSeries σ K) : MvPowerSeries σ K :=
  ∑ i, cellTerm p h (x i) (y i)

/-- The matrix test in the manuscript, expressed before passing to the ring
of jets. A coefficient has to be a multiple of `p` with *integral* quotient. -/
def GammaCongruence (O : Subring K) (H p h : ℕ) (x y : ι → MvPowerSeries σ K) : Prop :=
  ∀ d : σ →₀ ℕ, d.degree ≤ H → ∃ r ∈ O, coeff d (gamma p h x y) = (p : K) * r

/-- Data on one primitive direction coming from the one-variable comparisons
preceding `lem:matrix`. The coefficients are those of the same series in every
cell. Only the first `H+1` coefficients occur in the jet ring. -/
structure Factor (σ : Type*) [Finite σ] (O : Subring K) (H p : ℕ) where
  series : PowerSeries K
  normalized : PowerSeries.coeff 0 series = 1
  scaled : ∀ n ≤ H, PowerSeries.coeff n series * (p : K) ^ n ∈ O
  additive : ∀ x ∈ integralJets σ O H, x ∈ nilradical (Jet σ K H) →
             ∀ y ∈ integralJets σ O H, y ∈ nilradical (Jet σ K H) →
    let a := fun n ↦ jet (σ := σ) H (C (PowerSeries.coeff n series))
    Compared (integralJets σ O H) (evaluate H a x * evaluate H a y) (evaluate H a (x + y))

variable {O : Subring K} {H p : ℕ}

def Factor.value (F : Factor σ O H p) (x : Jet σ K H) : Jet σ K H :=
  evaluate H (fun n ↦ jet H (C (PowerSeries.coeff n F.series))) x

/-- The cancellation across cells for one exit. The individual values need
not belong to the integral subring. -/
theorem Factor.prod_mem (F : Factor σ O H p) {h : ℕ} {x y : ι → MvPowerSeries σ K}
    (hx : ∀ i, IntegralThrough O H (x i)) (hy : ∀ i, IntegralThrough O H (y i))
    (hy0 : ∀ i, constantCoeff (y i) = 0) (hg : GammaCongruence O H p h x y) :
    (∏ i, F.value (jet H (cellTerm p h (x i) (y i)))) ∈ integralJets σ O H := by
  let a : ℕ → Jet σ K H := fun n ↦ jet H (C (PowerSeries.coeff n F.series))
  let z := fun i ↦ jet H (cellTerm p h (x i) (y i))
  have hz (i : ι) (_ : i ∈ univ) : z i ∈ integralJets σ O H := by
    unfold z cellTerm
    rw [map_mul, map_pow]
    exact (integralJets σ O H).mul_mem
      ((integralJets σ O H).pow_mem (jet_mem_iff.mpr (hx i)) _) (jet_mem_iff.mpr (hy i))
  have hn (i : ι) (_ : i ∈ univ) : z i ∈ nilradical (Jet σ K H) := by
    apply jet_nilpotent
    simp [cellTerm, hy0]
  have ha : a 0 = 1 := by simp [a, F.normalized]
  apply (compared_evaluate_sum ha F.additive univ z hz hn).mem
  apply evaluate_mem_of_scaled (p := jet H (C (p : K)))
  · intro n hn'
    unfold a
    rw [← map_pow, ← map_mul, ← map_pow, ← map_mul]
    exact jet_C_mem (F.scaled n hn')
  · have hd := (jet_divisible_iff (O := O) (H := H) (p := (p : K))
      (f := gamma p h x y)).mpr hg
    simpa only [gamma, map_sum, z] using hd

/-- Algebraic form of Lemma `lem:matrix` in §8.

The first hypotheses assert the normalization and the diagonal comparison
with the previously separated factors, cell by cell. The matrix congruences
combine these comparisons across cells and imply integrality of the frame
product itself. The finite exit index ranges over the factors retained in the
truncation. An integral factor can always be absorbed in `Compared`. -/
theorem matrix_congruence {b : K} (hb : b ∈ O) (htwo : 2 * b = 1)
    (U : ι → MvPowerSeries σ K) (F : E → Factor σ O H p)
    (h : E → ℕ) (x y : E → ι → MvPowerSeries σ K)
    (hU : ∀ i, constantCoeff (U i) = 1)
    (hdiag : ∀ i, Compared (integralJets σ O H) ((jet H (U i)) ^ 2)
      (∏ e, (F e).value (jet H (cellTerm p (h e) (x e i) (y e i)))))
    (hx : ∀ e i, IntegralThrough O H (x e i)) (hy : ∀ e i, IntegralThrough O H (y e i))
    (hy0 : ∀ e i, constantCoeff (y e i) = 0)
    (hg : ∀ e, GammaCongruence O H p (h e) (x e) (y e)) :
    IntegralThrough O H (∏ i, U i) := by
  apply jet_mem_iff.mp
  have htwo' : 2 * jet (σ := σ) H (C b) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (fun r : K ↦ jet (σ := σ) H (C r)) htwo
  apply normalized_sqrt_mem _ (jet_C_mem hb) htwo' (jet_prod_normalized hU)
  rw [map_prod, ← prod_pow]
  apply (compared_prod univ (fun i _ ↦ hdiag i)).mem
  rw [prod_comm]
  exact (integralJets σ O H).prod_mem fun e _ ↦
    (F e).prod_mem (hx e) (hy e) (hy0 e) (hg e)

/-- After undoing the prime-to-`p` change of variables, the theta comparison
expresses each translated section as the frame times an integral smooth factor.
The statement allows arbitrary integral linear combinations of such products. -/
theorem translated_sections {T : Type*} [Fintype T]
    {U : ι → MvPowerSeries σ K} (hU : IntegralThrough O H (∏ i, U i))
    (V : T → ι → MvPowerSeries σ K) (w : T → K) (hw : ∀ t, w t ∈ O)
    (hcomp : ∀ t i, Compared (integralJets σ O H) (jet H (V t i)) (jet H (U i))) :
    IntegralThrough O H (∑ t, C (w t) * ∏ i, V t i) := by
  apply jet_mem_iff.mp
  rw [map_sum]
  apply (integralJets σ O H).sum_mem
  intro t _
  rw [map_mul, map_prod]
  apply (integralJets σ O H).mul_mem (jet_C_mem (hw t))
  apply (compared_prod univ (fun i _ ↦ hcomp t i)).mem
  rw [← map_prod]
  exact jet_mem_iff.mpr hU

end Frame

section Directions

variable {R A B D I : Type*} [CommRing R] [Fintype A] [Fintype B] [Fintype D] [Fintype I]

/-- Frobenius orthogonality survives all linear combinations, even when the
characteristic-`p` ring is nonreduced. Here `a` and `b` index the two lists of
directions, and `u` indexes the input coordinate. -/
theorem frobenius_orthogonal (p h : ℕ) [Fact p.Prime] [CharP R p]
    (s : A → I → R) (t : B → I → R) (v : A → R) (w : B → R)
    (hst : ∀ a b, ∑ u, s a u ^ p ^ h * t b u = 0) :
    ∑ u, (∑ a, s a u * v a) ^ p ^ h * (∑ b, t b u * w b) = 0 := by
  simp_rw [sum_pow_char_pow p h, mul_pow, sum_mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  rw [sum_comm]
  apply sum_eq_zero
  intro b _
  calc
    _ = (∑ u, s a u ^ p ^ h * t b u) * (v a ^ p ^ h * w b) := by
      rw [sum_mul]
      exact sum_congr rfl fun u _ ↦ by ring
    _ = 0 := by rw [hst, zero_mul]

/-- Passage to the full quotient by `p`, followed by summation over the rows.
If `p` is already a unit the divisibility is automatic. -/
theorem directions_dvd (p h : ℕ) [Fact p.Prime]
    (s : A → I → R) (t : B → I → R) (v : D → A → R) (w : D → B → R)
    (hst : ∀ a b, (p : R) ∣ ∑ u, s a u ^ p ^ h * t b u) :
    (p : R) ∣ ∑ d, ∑ u, (∑ a, s a u * v d a) ^ p ^ h * (∑ b, t b u * w d b) := by
  by_cases hp : IsUnit (p : R)
  · exact hp.dvd
  let P : Ideal R := Ideal.span {(p : R)}
  let q := Ideal.Quotient.mk P
  let : CharP (R ⧸ P) p := CharP.quotient R p hp
  have hq (x : R) : (p : R) ∣ x ↔ q x = 0 :=
    (Ideal.mem_span_singleton (x := x) (y := (p : R))).symm.trans
      Ideal.Quotient.eq_zero_iff_mem.symm
  rw [hq, map_sum]
  apply sum_eq_zero
  intro d _
  simp only [map_sum, map_mul, map_pow]
  apply frobenius_orthogonal p h (fun a u ↦ q (s a u)) (fun b u ↦ q (t b u))
    (fun a ↦ q (v d a)) (fun b ↦ q (w d b))
  intro a b
  simpa only [map_sum, map_mul, map_pow] using (hq _).mp (hst a b)

open MvPowerSeries

variable {σ K : Type*} [CommRing K] {O : Subring K}

/-- The substituted linear Lie variables in the proof of `lem:schur`.
The integral coefficients and variables are mapped to the ambient series
ring only after forming the linear combination. -/
def linearDirections (s : A → I → O) (v : D → A → MvPowerSeries σ O) (i : D × I) :
    MvPowerSeries σ K :=
  MvPowerSeries.map O.subtype (∑ a, C (s a i.2) * v i.1 a)

/-- A direct construction of the exact input to `matrix_congruence` from
the congruences on directions. It works for any finite lists and any integral
jet variables. -/
theorem gamma_of_directions (H p h : ℕ) [Fact p.Prime]
    (s : A → I → O) (t : B → I → O)
    (v : D → A → MvPowerSeries σ O) (w : D → B → MvPowerSeries σ O)
    (hst : ∀ a b, (p : O) ∣ ∑ u, s a u ^ p ^ h * t b u) :
    GammaCongruence O H p h (linearDirections s v) (linearDirections t w) := by
  have hst' (a : A) (b : B) :
      (p : MvPowerSeries σ O) ∣ ∑ u, C (s a u) ^ p ^ h * C (t b u) := by
    simpa only [map_sum, map_mul, map_pow, map_natCast] using
      map_dvd (C (σ := σ)) (hst a b)
  obtain ⟨g, hg⟩ := directions_dvd p h (fun a u ↦ C (s a u))
    (fun b u ↦ C (t b u)) v w hst'
  have he : gamma p h (linearDirections s v) (linearDirections t w) =
      C (p : K) * MvPowerSeries.map O.subtype g := by
    have hm := congrArg (MvPowerSeries.map O.subtype) hg
    simp only [gamma, Fintype.sum_prod_type, cellTerm, linearDirections,
      map_sum, map_mul, map_pow, map_natCast] at hm ⊢
    exact hm
  intro d _
  refine ⟨_, (coeff d g).property, ?_⟩
  rw [he, coeff_C_mul, coeff_map]
  rfl

end Directions

end Colmez.MatrixCongruence
