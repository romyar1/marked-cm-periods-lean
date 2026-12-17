import Colmez.EvaluationTerminal
import Colmez.FinalEstimate
import Colmez.ThinChain
import Mathlib.FieldTheory.Normal.Basic

/-!
# From the evaluated columns to the inequalities in the final window

Here `β` is the mean of the exit fractions, while the column bounds use
individual embeddings. The two averaging steps are justified separately.
For primes above the cutoff only integrality is needed, except for the
terminal prime, where the lattice charge replaces the zero exit gain.
-/

noncomputable section

namespace Colmez

open NumberField Finset
open scoped Matrix ComplexOrder Real

local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩

def windowPrimes (Y : ℕ) : Finset Nat.Primes := (Finset.Iic Y).subtype Nat.Prime

@[simp] theorem mem_windowPrimes {Y : ℕ} {p : Nat.Primes} :
    p ∈ windowPrimes Y ↔ p.val ≤ Y := by
  change (⟨p.val, p.property⟩ : Subtype Nat.Prime) ∈ (Finset.Iic Y).subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype, Finset.mem_Iic]

theorem sum_windowPrimes (Y : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ windowPrimes Y, f p.val = ∑ p ∈ Nat.primesLE Y, f p := by
  refine Finset.sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    (fun _ _ => rfl)
  · exact fun p hp => Nat.mem_primesLE.mpr ⟨mem_windowPrimes.mp hp, p.property⟩
  · intro p hp
    obtain ⟨h, hp'⟩ := Nat.mem_primesLE.mp hp
    exact ⟨⟨p, hp'⟩, mem_windowPrimes.mpr h, rfl⟩

variable {K J L : Type*} [Field K] [NumberField K] [Fintype J] [Fintype L] {r : ℕ}

/-- The exit sum at one finite embedding, using the fixed-field fractions. -/
def localExit (p : Nat.Primes) (Y : ℕ) (b : ℕ → ℝ) :=
  exitWeight (fun _ => b) p.val Y

theorem localExit_above_cutoff {p : Nat.Primes} {Y : ℕ} (hY : 0 < Y) (hp : Y < p.val)
    (b : ℕ → ℝ) : localExit p Y b = 0 := by
  rw [localExit, exitWeight_eq_sum _ p.property.one_lt hY, Nat.log_of_lt hp]
  simp

theorem average_localExit {p : Nat.Primes} {Y : ℕ} (hY : 0 < Y)
    (b : (K →+* PadicAlgCl p.val) → ℕ → ℝ) (β : ℕ → ℕ → ℝ)
    (hb : ∀ h, 0 < h → (∑ ι, b ι h) / Module.finrank ℚ K = β p.val h) :
    (∑ ι, localExit p Y (b ι)) / Module.finrank ℚ K = exitWeight β p.val Y := by
  simp only [localExit, exitWeight_eq_sum _ p.property.one_lt hY]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [← Finset.sum_mul, ← hb h (Finset.mem_Icc.mp hh).1]
  ring

/-- The coordinate estimate in the integral gauge. The loss `e` here is
for the whole chain. For `p > Y` the condition is ordinary integrality. -/
def EntryEstimate (w : ImageWindow) (p : Nat.Primes) (b : ℕ → ℝ) (e : ℝ)
    (z : PadicAlgCl p.val) : Prop :=
  if p.val ≤ w.Y then ‖z‖ ≤ (p.val : ℝ) ^ (-(w.scale * localExit p w.Y b - e))
  else ‖z‖ ≤ 1

def logGain (w : ImageWindow) (p : Nat.Primes) (b : ℕ → ℝ) (e : ℝ) : ℝ :=
  if p.val ≤ w.Y then (w.scale * localExit p w.Y b - e) * Real.log p.val else 0

theorem EntryEstimate.exp_le {w : ImageWindow} {p : Nat.Primes} {b : ℕ → ℝ} {e : ℝ}
    {z : PadicAlgCl p.val} (h : EntryEstimate w p b e z) :
    ‖z‖ ≤ Real.exp (-logGain w p b e) := by
  unfold EntryEstimate at h
  unfold logGain
  split at h
  · rename_i hp
    have hp' : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
    rw [Real.rpow_def_of_pos hp', mul_neg, mul_comm (Real.log _)] at h
    simpa [hp] using h
  · rename_i hp
    simpa [hp] using h

/-- At a good prime the inertia average is a single indicator. Thus the
exit sum in the product formula equals the sum used on each edge. -/
theorem localExit_indicator {p : Nat.Primes} {Y : ℕ} (hY : 0 < Y)
    (exit : ℕ → Prop) [DecidablePred exit] {S : Finset ℕ}
    (hS : ∀ h, h ∈ S ↔ 0 < h ∧ exit h ∧ p.val ^ h < Y) :
    localExit p Y (fun h => if exit h then 1 else 0) = exitGain p.val Y S := by
  rw [exitGain_eq_tsum hY exit hS, localExit, exitWeight]
  apply tsum_congr
  intro h
  by_cases he : exit h <;> simp [he]

/-- The full good-prime chain estimate implies the coordinate estimate,
with the error multiplied by the number of edges. -/
theorem EntryEstimate.of_schur {w : ImageWindow} {p : Nat.Primes} {m k H : ℕ}
    {J B : ℝ} {ι T : Type*} (hm : w.m = m) (hY : 0 < w.Y) (hk : 2 ≤ k)
    (hH : 1 ≤ H) (hJ : 0 ≤ J) (hB : 0 ≤ B) (marks : Finset ι)
    (hmarks : w.A = marks.card) (exit : ℕ → Prop) [DecidablePred exit] (S : Finset ℕ)
    (hS : ∀ h, h ∈ S ↔ 0 < h ∧ exit h ∧ p.val ^ h < w.Y)
    (long : ι → ℕ → Prop) (C : Fin m → ι → ℕ → ℝ)
    (hC : ∀ e, ∀ i ∈ marks, ∀ h ∈ S, C e i h ≤ w.a / (w.Y : ℝ) + J)
    (hlong : ∀ i ∈ marks, ∀ h ∈ S, long i h → 2 ^ k ∣ p.val ^ h + 1)
    (terms : Finset T) (coeff : T → PadicAlgCl p.val)
    (entry : T → Fin m → PadicAlgCl p.val)
    (hcoeff : ∀ t ∈ terms, ‖coeff t‖ ≤ 1)
    (hint : ∀ t ∈ terms, ∀ e, ‖entry t e‖ ≤ 1)
    (hschur : (∀ i ∈ marks, ∀ h ∈ S, ¬ long i h) →
      ∀ t ∈ terms, ∀ e, entry t e ≠ 0 →
      (∑ i ∈ marks, ∑ h ∈ S, (w.a * (p.val : ℝ)⁻¹ ^ h - C e i h)) -
        B * (1 + Real.logb p.val H) ≤ -Real.logb p.val ‖entry t e‖) :
    EntryEstimate w p (fun h => if exit h then 1 else 0)
      (w.m * goodPrimeError (2 ^ k) w.Y H w.A w.a J B p.val)
      (∑ t ∈ terms, coeff t * ∏ e, entry t e) := by
  have h := goodPrimeChain_of_schur p.property hk hH (Nat.cast_nonneg w.a) hJ hB marks S
    (fun i hi => ⟨((hS i).mp hi).1, ((hS i).mp hi).2.2⟩) long C hC hlong terms coeff entry
    hcoeff hint hschur
  rw [← localExit_indicator hY exit hS] at h
  unfold EntryEstimate
  split
  · rw [ImageWindow.scale, hm, hmarks]
    convert h using 2
    ring
  · rename_i hp
    have hp' := lt_of_not_ge hp
    rw [localExit_above_cutoff hY hp', goodPrimeError_of_ge hp'.le] at h
    simpa using h

/-- Budget for the good-prime errors on an arbitrary finite set, before
adding any fixed-prime errors. -/
theorem good_window_error (w : ImageWindow) {D H : ℕ} {J B : ℝ}
    (hD : 4 ≤ D) (hY : 0 < w.Y) (hH : 1 ≤ H) (hm : 0 ≤ w.m)
    (hA : 0 ≤ w.A) (hJ : 0 ≤ J) (hB : 0 ≤ B) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    2 * ∑ p ∈ P, w.m * goodPrimeError D w.Y H w.A w.a J B p * Real.log p ≤
      2 * w.m * (w.A * w.a * (2 * (1 + Real.log w.Y) ^ 2 / D) +
        w.A * J * ((Real.log 4 + 4) * w.Y) + B * ((Real.log 4 + Real.log H) * w.Y)) := by
  simpa only [mul_assoc, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left
    (goodPrimeError_log_sum_le hD hY hH hA (Nat.cast_nonneg w.a) hJ hB P hP)
    (show 0 ≤ 2 * w.m by positivity)

/-- Data on the actual matrices for one set of parameters. Neither a
product-formula inequality nor a determinant bound is part of the data. -/
structure ImageColumns (w : ImageWindow) (β : ℕ → ℕ → ℝ)
    (K J L : Type*) [Field K] [NumberField K] [Fintype J] [Fintype L] (r : ℕ) where
  c : K →+* K
  invol : Function.Involutive c
  G : Matrix J J K
  V : Matrix J (Fin r) K
  rank_pos : 0 < r
  σ₀ : K →+* ℂ
  conj : ∀ x, σ₀ (c x) = star (σ₀ x)
  pos : (G.map σ₀).PosDef
  independent : Function.Injective (V.map σ₀).mulVec
  T : Matrix L J ℂ
  gram : ∀ σ : K →+* ℂ, G.map σ = Tᴴ * T
  B : (K →+* ℂ) → ℝ
  columns : ∀ (σ : K →+* ℂ) i, ‖hilbertColumns (T * V.map σ) i‖ ^ 2 ≤ Real.exp (B σ)
  arch : w.arch = (∑ σ, B σ) / Module.finrank ℚ K
  N : Nat.Primes
  aux : ℕ
  terminal_eq : w.N = N.val
  aux_eq : w.M = aux
  above_cutoff : ∀ p : Nat.Primes, p.val ∣ aux ∨ p = N → w.Y < p.val
  frac : ∀ p : Nat.Primes, (K →+* PadicAlgCl p.val) → ℕ → ℝ
  average : ∀ p h, 0 < h → (∑ ι, frac p ι h) / Module.finrank ℚ K = β p.val h
  err : ℕ → ℝ
  finite : w.finite = 2 * ∑ p ∈ Nat.primesLE w.Y,
    (w.scale * exitWeight β p w.Y - err p) * Real.log p
  error : 2 * ∑ p ∈ Nat.primesLE w.Y, err p * Real.log p ≤ w.finiteError
  integral : ∀ (p : Nat.Primes) (ι : K →+* PadicAlgCl p.val) i j, ‖ι (G i j)‖ ≤ 1
  localColumns : ∀ p : Nat.Primes, p ≠ N → ∀ ι : K →+* PadicAlgCl p.val,
    ∃ U : Matrix J J K, (U.map c)ᵀ * G * U = G ∧
      (∀ i j, EntryEstimate w p (frac p (ι.comp c)) (err p.val) (ι (c ((U * V) i j)))) ∧
      (∀ i j, EntryEstimate w p (frac p ι) (err p.val) (ι ((U * V) i j)))
  sourceDim : ℕ
  rank : (sourceDim : ℝ) ≤ 2 * r
  f : ℕ
  b : ℕ
  charge : w.charge = w.m * f * b * Real.log N.val
  terminal : TerminalClearing c G V N w.charge (sourceDim * w.charge)

namespace ImageColumns

variable {w : ImageWindow} {β : ℕ → ℕ → ℝ} (d : ImageColumns w β K J L r)

/-- Both level primes have zero exit contribution. At the terminal prime
the subsequent charge comes entirely from the controlled lattice index
and the direct lift bound. -/
theorem level_zero (hY : 0 < w.Y) (p : Nat.Primes) (hp : p.val ∣ d.aux ∨ p = d.N)
    (ι : K →+* PadicAlgCl p.val) : localExit p w.Y (d.frac p ι) = 0 :=
  localExit_above_cutoff hY (d.above_cutoff p hp) _

theorem mean_gain (hY : 0 < w.Y) (p : Nat.Primes) (hp : p.val ≤ w.Y) :
    (∑ ι, logGain w p (d.frac p ι) (d.err p.val)) / Module.finrank ℚ K =
      (w.scale * exitWeight β p.val w.Y - d.err p.val) * Real.log p.val := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [← average_localExit hY (d.frac p) β (d.average p)]
  simp only [logGain, hp, ↓reduceIte, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  field_simp

include d in
/-- Derive the product inequality required by `ImageWindow.Bounds`. -/
theorem product (hm : 0 < w.m) (hY : 0 < w.Y) : w.finite ≤ w.arch + 8 * w.charge := by
  have hN : d.N ∉ windowPrimes w.Y := by
    rw [mem_windowPrimes]
    exact (d.above_cutoff d.N (.inr rfl)).not_ge
  let a := fun (p : Nat.Primes) ι => logGain w p (d.frac p ι) (d.err p.val)
  have htail : ∀ p ∉ windowPrimes w.Y, p ≠ d.N → ∀ ι, 0 ≤ a p ι := by
    intro p hp _ ι
    rw [mem_windowPrimes] at hp
    simp [a, logGain, hp]
  have hb : 0 ≤ w.charge := by
    rw [d.charge]
    have hlog := Real.log_pos (show (1 : ℝ) < d.N.val by exact_mod_cast d.N.property.one_lt)
    positivity
  rw [d.arch, d.finite, ← sum_windowPrimes]
  have h := normalized_image_bound d.c d.invol d.G d.V d.rank_pos d.σ₀ d.conj d.pos
    d.independent d.T d.gram d.B d.columns (windowPrimes w.Y) d.N hN a htail d.integral
    (by
      intro p hp ι
      obtain ⟨U, hU, h₁, h₂⟩ := d.localColumns p hp ι
      exact ⟨U, hU, fun i j => (h₁ i j).exp_le, fun i j => (h₂ i j).exp_le⟩)
    hb d.rank le_rfl d.terminal
  apply le_trans _ h
  exact le_of_eq (congrArg (fun z : ℝ => 2 * z)
    (Finset.sum_congr rfl fun p hp => (d.mean_gain hY p (mem_windowPrimes.mp hp)).symm))

include d in
theorem finite_bound : w.scale * primeWeight β w.Y - w.finiteError ≤ w.finite := by
  rw [d.finite, primeWeight]
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  linarith only [d.error]

include d in
/-- Assemble the exact hypotheses of the final comparison from columns,
the scale relations, the level choice and the archimedean estimate. -/
theorem bounds (H D : ℝ) (hm : 0 < w.m) (ha : 0 < w.a) (hA : 0 < w.A)
    (ho : 0 < w.o) (hM : 0 < w.M) (hd : 0 < w.rd) (hY : 0 < w.Y)
    (ratio : (w.a : ℝ) = w.o * w.Y)
    (level : w.m * Real.log w.o + (w.m - 1) * Real.log (w.M * w.rd / (2 * π))
      - 15 / 2 * w.L ≤ Real.log w.N)
    (complexBound : w.arch ≤ w.m * w.A * (Real.log w.a.factorial +
      w.a * (Real.log w.M + (2 * H + Real.log (w.rd / D)))) -
      w.A * w.a * Real.log w.N + w.archError) :
    w.Bounds H D (primeWeight β w.Y) :=
  ⟨hm, ha, hA, ho, hM, hd, hY, ratio, level, complexBound, d.finite_bound, d.product hm hY⟩

end ImageColumns


/-- Uniform counting measure pushes forward along a surjective group
homomorphism. Right translation downstairs lifts to right translation
upstairs. -/
theorem mean_surjective_hom {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (q : G →* H) (hq : Function.Surjective q) (f : H → ℝ) :
    (∑ s, f (q s)) / Fintype.card G = (Fintype.card H : ℝ)⁻¹ * ∑ s, f s := by
  have h (y : H) : (∑ x : G, f (q x * y)) = ∑ x, f (q x) := by
    obtain ⟨z, rfl⟩ := hq y
    simp only [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight z) (fun x => f (q x))
  have hsum : (Fintype.card H : ℝ) * (∑ s, f (q s)) =
      Fintype.card G * ∑ s, f s := by
    calc
      _ = ∑ y : H, ∑ x : G, f (q x * y) := by
        simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        have hx (x : G) : (∑ y : H, f (q x * y)) = ∑ y, f y :=
          Equiv.sum_comp (Equiv.mulLeft (q x)) f
        simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hg : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hh : (Fintype.card H : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith only [hsum]

section NormalField

variable [Normal ℚ K] {F X : Type*} [Field F] [NumberField F] [Normal ℚ F]
    [Algebra F K] [MulAction (F ≃ₐ[ℚ] F) X]

/-- If an embedding is the base embedding composed with σ, the prime and
its decomposition data are transported by σ⁻¹. -/
def padicConjugators {p : Nat.Primes} (ι₀ : K →+* PadicAlgCl p.val) :
    (K →+* PadicAlgCl p.val) ≃ (K ≃ₐ[ℚ] K) := by
  letI := ι₀.toAlgebra
  exact ((RingHom.equivRatAlgHom K _).trans (Normal.algHomEquivAut ℚ _ K)).trans (Equiv.inv _)

theorem padicConjugators_apply {p : Nat.Primes} (ι₀ ι : K →+* PadicAlgCl p.val) (x : K) :
    ι ((padicConjugators ι₀ ι) x) = ι₀ x := by
  let _ := ι₀.toAlgebra
  let e := (RingHom.equivRatAlgHom K (PadicAlgCl p.val)).trans
    (Normal.algHomEquivAut ℚ (PadicAlgCl p.val) K)
  have h : ∀ y : K, ι₀ ((e ι) y) = ι y :=
    fun y => congrArg (fun g : K →+* PadicAlgCl p.val => g y) (e.symm_apply_apply ι)
  rw [← h]
  change ι₀ (e ι ((e ι).symm x)) = ι₀ x
  rw [AlgEquiv.apply_symm_apply]

/-- Exit fraction for an embedding of the field of definition, restricted
to the fixed normal closure on which the marked set is defined. -/
def embeddingExit (D : FrobeniusData (F ≃ₐ[ℚ] F)) (S : Set X) (τ : X)
    (p : Nat.Primes) (ι₀ ι : K →+* PadicAlgCl p.val) (h : ℕ) : ℝ :=
  exitFraction S τ (D.inertia p.val) (D.frobenius p.val ^ h)
    (AlgEquiv.restrictNormalHom F (padicConjugators ι₀ ι))

/-- The embedding average in the determinant is the coefficient entering
the fixed-field prime sum. This also applies to nontrivial inertia. -/
theorem average_embeddingExit (D : FrobeniusData (F ≃ₐ[ℚ] F)) (S : Set X) (τ : X)
    (p : Nat.Primes) (ι₀ : K →+* PadicAlgCl p.val) (h : ℕ) :
    (∑ ι, embeddingExit D S τ p ι₀ ι h) / Module.finrank ℚ K = D.beta S τ p.val h := by
  let q := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) F
  let f := exitFraction S τ (D.inertia p.val) (D.frobenius p.val ^ h)
  have hq : Function.Surjective q := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := F) K
  change (∑ ι, f (q (padicConjugators ι₀ ι))) / Module.finrank ℚ K = _
  rw [(padicConjugators ι₀).sum_comp (fun g => f (q g)),
    ← Embeddings.card K (PadicAlgCl p.val), Fintype.card_congr (padicConjugators ι₀)]
  exact mean_surjective_hom q hq f

end NormalField

end Colmez
