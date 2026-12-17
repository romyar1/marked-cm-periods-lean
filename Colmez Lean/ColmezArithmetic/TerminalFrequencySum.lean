import ColmezArithmetic.TerminalFrequency

/-!
# Class sums from simultaneous Fourier expansions

The term index may contain the full class tuple and every auxiliary
translation. The selector reads a single coordinate of a product of
finite column spaces, so different edges may have different widths.
-/
noncomputable section
open New Finset Matrix
open scoped Classical
namespace Colmez.Terminal

variable {N f t b : ℕ} [Fact N.Prime] {J I : Type} [Fintype I]
    (ψ : AddChar (Fin f → ZMod N) (PadicAlgCl N)) (hψ : ∀ p, ∃ x, ψ (Pi.single p x) ≠ 1)
    (r : Fin (2*t) → ℕ) (hr : ∀ j, r j ≤ b)
    (e : ∀ j, Column N f (r j)) (y : I → ∀ j, Column N f (r j))
    (v : J → PadicAlgCl N) (a : I → J → PadicAlgCl N)
    (ha : ∀ i k, ‖a i k‖ ≤ 1)
    (hv : v = ∑ i, (∏ j, frequency ψ (y i j) (e j)) • a i)

include hψ hr ha hv in
theorem frequency_sum : Nonempty (ClassSum N t f b v) := by
  let X := ∀ j, Column N f (r j)
  let β := (Fintype.equivFin I).symm
  let put (j : Fin (2*t)) (u : Column N f (r j)) : X := Pi.single j u
  let get (j : Fin (2*t)) (x : X) := x j
  have h (j : Fin (2*t)) : Function.LeftInverse (get j) (put j) := fun u => by simp only [get,put,Pi.single_eq_same]
  obtain ⟨U,hU⟩ : ∃ U : Set X, ∀ x, x ∈ U := ⟨Set.univ, fun x => Set.mem_univ x⟩
  refine ⟨⟨X, Fintype.card I, r, hr, ψ, hψ, fun _ => U, get, e,
    fun i j => selectMode ψ (put j) (y (β i) j), ?_, fun i => a (β i), fun i => ha (β i), ?_⟩⟩
  · intro i j z
    have hh := select_mode ψ (put j) (get j) U hU (h j) hψ (y (β i) j) z
    refine le_trans (le_of_eq (congrArg norm ?_)) (show ‖(if z = y (β i) j then 1 else 0 : PadicAlgCl N)‖ ≤ 1 from by split <;> simp)
    exact hh
  · refine (hv.trans (β.sum_comp (fun i => (∏ j, frequency ψ (y i j) (e j)) • a i)).symm).trans ?_
    refine sum_congr rfl fun i _ => ?_
    refine congrArg (fun z : PadicAlgCl N => z • a (β i)) (prod_congr rfl fun j _ => ?_)
    exact (select_indicator ψ (put j) (get j) U hU (h j) (y (β i) j) (e j)).symm

variable (ι : ℂ ≃+* PadicAlgCl N) (χ : AddChar (Fin f → ZMod N) ℂ)

def readChar : AddChar (Fin f → ZMod N) (PadicAlgCl N) :=
  ⟨fun x => ι (χ x), by simp, fun x y => by rw [χ.map_add_eq_mul, map_mul]⟩

theorem read_nontrivial (hχ : ∀ p, ∃ x, χ (Pi.single p x) ≠ 1) :
    ∀ p, ∃ x, readChar ι χ (Pi.single p x) ≠ 1 := by
  intro p
  obtain ⟨x,hx⟩ := hχ p
  exact ⟨x, fun h => hx (ι.injective (h.trans (map_one ι).symm))⟩

theorem read_frequency {d : ℕ} (u v : Column N f d) :
    ι (frequency χ u v) = frequency (readChar ι χ) u v := by
  simp only [frequency, map_mul, map_inv₀, map_pow, map_natCast]
  rfl

end Colmez.Terminal
