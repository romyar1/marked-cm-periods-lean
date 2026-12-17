import Colmez.EvaluationLattice

/-!
# Section 10.5. Successive integral conditions on the source

At step `n` the operator power takes values in the larger lattice only
on the submodule cut out by the previous tests. No preservation of the
smaller lattice by the operator is assumed.
-/

noncomputable section

namespace Colmez

open Module Submodule IsDiscreteValuationRing

variable {R M E : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E]

/-- Colength adds along a chain of two submodules. -/
theorem colength_step (Q P : Submodule R M) (h : Q ≤ P) :
    Module.length R (M ⧸ Q) =
      Module.length R (P ⧸ Q.comap P.subtype) + Module.length R (M ⧸ P) := by
  let g := Q.mkQ.comp P.subtype
  have hk : LinearMap.ker g = Q.comap P.subtype := by rw [LinearMap.ker_comp, Q.ker_mkQ]
  have hr : LinearMap.range g = P.map Q.mkQ := by rw [LinearMap.range_comp, P.range_subtype]
  rw [← hk, g.quotKerEquivRange.length_eq, hr,
    ← (Submodule.quotientQuotientEquivQuotient Q P h).length_eq]
  let S := P.map Q.mkQ
  exact Module.length_eq_add_of_exact S.subtype S.mkQ S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_iff.mpr (S.ker_mkQ.trans S.range_subtype.symm))

/-- The conditions for the first `n` powers of `U`, starting at power zero. -/
def terminalTests (f : M →ₗ[R] E) (U : Module.End R E) (L : Submodule R E) (n : ℕ) :
    Submodule R M where
  carrier := {x | ∀ i < n, (U ^ i) (f x) ∈ L}
  zero_mem' := fun i _ => by simp
  add_mem' := fun {x y} hx hy i hi => by
    rw [map_add, map_add]
    exact L.add_mem (hx i hi) (hy i hi)
  smul_mem' := fun a x hx i hi => by
    rw [map_smul, map_smul]
    exact L.smul_mem a (hx i hi)

theorem mem_terminalTests_iff (f : M →ₗ[R] E) (U : Module.End R E) (L : Submodule R E)
    (n : ℕ) (x : M) :
    x ∈ terminalTests f U L n ↔ ∀ i < n, (U ^ i) (f x) ∈ L := Iff.rfl

/-- Each new test costs at most the colength of the adapted lattice in
the larger lattice. The map `f` may be the inclusion of the integral
simultaneous trace kernel. -/
theorem terminalTests_length_le (f : M →ₗ[R] E) (U : Module.End R E) (L D : Submodule R E)
    (hf : ∀ x, f x ∈ D) (hU : ∀ x ∈ L, U x ∈ D) (n : ℕ) :
    Module.length R (M ⧸ terminalTests f U L n) ≤
      n * Module.length R (D ⧸ L.comap D.subtype) := by
  induction n with
  | zero =>
    have ht : terminalTests f U L 0 = ⊤ := by ext; simp [mem_terminalTests_iff]
    simp [ht, Module.length_eq_zero, Submodule.Quotient.subsingleton_iff]
  | succ n ih =>
    let P := terminalTests f U L n
    let Q := terminalTests f U L (n + 1)
    have hqp : Q ≤ P := fun _ hx i hi => hx i (Nat.lt_succ_of_lt hi)
    have hd (x : P) : (U ^ n) (f x) ∈ D := by
      cases n with
      | zero => exact hf x
      | succ j =>
        rw [pow_succ']
        exact hU _ (x.property j (Nat.lt_succ_self _))
    let g : P →ₗ[R] D :=
      (((U ^ n).comp f).comp P.subtype).codRestrict D hd
    have he : Q.comap P.subtype = (L.comap D.subtype).comap g := by
      ext x
      constructor
      · intro hx
        exact hx n (Nat.lt_succ_self _)
      · intro hx i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · exact x.property i h
        · exact hx
    rw [colength_step Q P hqp, he, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    exact add_le_add (length_comap_le _ g) ih

section Coordinates

variable {I J : Type*} [Fintype I]

/-- Count the degrees in a designated variable using coordinate symmetry.
Here `I` enumerates source classes with their weight and multiplicity, and
`w i j` is the total degree in variable `j` over all long marks. -/
theorem sum_weight_degrees [Fintype J] (w : I → J → ℕ) (j₀ : J) (d : ℕ)
    (hw : ∀ i, ∑ j, w i j = d)
    (hsym : ∀ j, ∃ e : Equiv.Perm I, ∀ i, w i j = w (e i) j₀) :
    Fintype.card J * (∑ i, w i j₀) = Fintype.card I * d := by
  have hs (j : J) : ∑ i, w i j = ∑ i, w i j₀ := by
    obtain ⟨e, he⟩ := hsym j
    exact Fintype.sum_equiv e _ _ he
  calc
    _ = ∑ j, ∑ i, w i j := by simp [hs]
    _ = _ := by rw [Finset.sum_comm]; simp [hw]

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- Divisibility tests on the source give a map to a product of cyclic
modules. Surjectivity onto the product is unnecessary. -/
theorem cyclic_tests_length_le (P : Submodule R M) (u : I → M →ₗ[R] R)
    (π : R) (w : I → ℕ) (h : ∀ x, (∀ i, π ^ w i ∣ u i x) → x ∈ P) :
    Module.length R (M ⧸ P) ≤ (∑ i, w i : ℕ) * addVal R π := by
  let J (i : I) : Ideal R := Ideal.span {π ^ w i}
  let g : M →ₗ[R] (∀ i, R ⧸ J i) := LinearMap.pi fun i => (J i).mkQ.comp (u i)
  have hk : LinearMap.ker g ≤ P := by
    intro x hx
    apply h x
    intro i
    exact Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (J i)).mp
      (congrFun (LinearMap.mem_ker.mp hx) i))
  refine (Module.length_le_of_surjective _ (Submodule.factor_surjective hk)).trans ?_
  rw [g.quotKerEquivRange.length_eq]
  refine (Module.length_le_of_injective g.range.subtype g.range.subtype_injective).trans ?_
  rw [Module.length_pi_of_fintype, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change Ring.ord R (π ^ w i) ≤ _
  rw [Ring.ord_eq_addVal, addVal_pow, nsmul_eq_mul]

/-- The precise index estimate of Proposition 10.1. In the ordinary DVR
length the right side contains the ramification factor `addVal R π`.
Dividing by this factor gives the paper's normalized bound. -/
theorem terminal_index [Fintype J] (f : M →ₗ[R] E) (U : Module.End R E)
    (L D : Submodule R E) (hf : ∀ x, f x ∈ D) (hU : ∀ x ∈ L, U x ∈ D)
    (π : R) (u : I → D →ₗ[R] R) (w : I → J → ℕ) (j₀ : J)
    {m A x b F : ℕ} (hm : 0 < m) (hA : A ≤ F) (hx : x ≤ Fintype.card J)
    (hw : ∀ i, ∑ j, w i j = A * (x * b))
    (hsym : ∀ j, ∃ e : Equiv.Perm I, ∀ i, w i j = w (e i) j₀)
    (hh : ∀ z : D, (∀ i, π ^ w i j₀ ∣ u i z) → (z : E) ∈ L) :
    let S := terminalTests f U L (m / 2 + 1)
    Module.length R (M ⧸ S) ≤ ↑(Fintype.card I * m * F * b) * addVal R π ∧
      ∀ z ∈ S, (U ^ (m / 2)) (f z) ∈ L := by
  intro S
  refine ⟨?_, fun z hz => hz _ (Nat.lt_succ_self _)⟩
  have hdeg := sum_weight_degrees w j₀ _ hw hsym
  have hsum : (∑ i, w i j₀) ≤ Fintype.card I * F * b := by
    have hk : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j₀⟩
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [hdeg]
    calc
      _ ≤ Fintype.card I * (F * (Fintype.card J * b)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hA (Nat.mul_le_mul_right _ hx))
      _ = _ := by ring
  have htimes : (m / 2 + 1) * (∑ i, w i j₀) ≤ Fintype.card I * m * F * b := by
    calc
      _ ≤ m * (Fintype.card I * F * b) := Nat.mul_le_mul (by omega) hsum
      _ = _ := by ring
  apply (terminalTests_length_le f U L D hf hU _).trans
  have hcyc := cyclic_tests_length_le (L.comap D.subtype) u π (fun i => w i j₀) hh
  apply (mul_le_mul_of_nonneg_left hcyc bot_le).trans
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htimes) bot_le

end Coordinates

end Colmez
