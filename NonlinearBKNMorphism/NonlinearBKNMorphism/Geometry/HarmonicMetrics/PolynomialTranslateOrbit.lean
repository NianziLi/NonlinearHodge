import NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixZariskiVelocity
import Batteries.Tactic.OpenPrivate

/-! Proposition 5.22. Right translates of a single polynomial on the ambient
product of two general linear groups form a finite dimensional algebraic
representation. No algebraicity of the action on the fibres is required. -/

noncomputable section
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open Module

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.RegularOrbit

set_option maxHeartbeats 2400000

variable {G I : Type} [Group G] {a : G → I → ℂ} {f h : G → ℂ}

/-- Separated polynomial expansion for multiplication, with a finite index set. -/
def Split (a : G → I → ℂ) (f : G → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (b c : J → G → ℂ),
    (∀ i, IsPoly a (b i)) ∧ (∀ i, IsPoly a (c i)) ∧
    ∀ x y, f (x * y) = ∑ i, c i y * b i x

theorem Split.const (a : G → I → ℂ) (k : ℂ) : Split a (fun _ => k) := by
  refine ⟨Unit,inferInstance,fun _ _ => k,fun _ _ => 1,
    fun _ => poly_const a k,fun _ => poly_const a 1,?_⟩
  intro x y
  simp

theorem Split.add (hf : Split a f) (hh : Split a h) : Split a (fun g => f g + h g) := by
  obtain ⟨J,_,b,c,hb,hc,he⟩ := hf
  obtain ⟨K,_,d,e,hd,he',heq⟩ := hh
  refine ⟨J ⊕ K,inferInstance,Sum.elim b d,Sum.elim c e,?_,?_,?_⟩
  · rintro (i|i)
    · exact hb i
    · exact hd i
  · rintro (i|i)
    · exact hc i
    · exact he' i
  · intro x y
    dsimp only
    rw [he,heq,Fintype.sum_sum_type]
    rfl

theorem Split.mul (hf : Split a f) (hh : Split a h) : Split a (fun g => f g * h g) := by
  obtain ⟨J,_,b,c,hb,hc,he⟩ := hf
  obtain ⟨K,_,d,e,hd,he',heq⟩ := hh
  refine ⟨J × K,inferInstance,fun p x => b p.1 x * d p.2 x,fun p y => c p.1 y * e p.2 y,
    fun i => (hb _).mul (hd _),fun i => (hc _).mul (he' _),?_⟩
  intro x y
  dsimp only
  rw [he,heq,Finset.sum_mul_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_mul_mul_comm _ _ _ _

theorem split_of_poly (ha : ∀ i, Split a (fun x => a x i)) (hf : IsPoly a f) :
    Split a f := by
  obtain ⟨P,hP⟩ := hf
  rw [← funext hP]
  clear hP
  induction P using MvPolynomial.induction_on with
  | C k => simpa only [MvPolynomial.eval_C] using Split.const a k
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (ha i)

open private ZariskiVelocity.forward ZariskiVelocity.backward from
  NonlinearBKNMorphism.Geometry.HarmonicMetrics.MatrixZariskiVelocity

theorem split_entries {n : ℕ} (r : G →* LinearUnits n) (j : Slot n → I)
    (he : ∀ x i, a x (j i) = entries (r x) i) (t : Slot n) :
    Split a (fun x => a x (j t)) := by
  have hp (s : Slot n) : IsPoly a (fun x => entries (r x) s) := by
    simp_rw [← he]
    exact poly_var a (j s)
  rcases t with ⟨b,i,l⟩
  cases b
  · refine ⟨Fin n,inferInstance,fun k x => entries (r x) (false,k,l),
      fun k y => entries (r y) (false,i,k),fun k => hp _,fun k => hp _,?_⟩
    intro x y
    dsimp only
    rw [he,map_mul,ZariskiVelocity.backward]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · refine ⟨Fin n,inferInstance,fun k x => entries (r x) (true,i,k),
      fun k y => entries (r y) (true,k,l),fun k => hp _,fun k => hp _,?_⟩
    intro x y
    dsimp only
    rw [he,map_mul,ZariskiVelocity.forward]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem split_product {n m : ℕ} (i : Slot n ⊕ Slot m) :
    Split productEntries (fun x : LinearUnits n × LinearUnits m => productEntries x i) := by
  cases i with
  | inl s => exact split_entries (MonoidHom.fst _ _) Sum.inl (fun _ _ => rfl) s
  | inr s => exact split_entries (MonoidHom.snd _ _) Sum.inr (fun _ _ => rfl) s

def orbit (f : G → ℂ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range (fun y x => f (x * y)))

theorem mem_orbit (f : G → ℂ) : f ∈ orbit f := by
  apply Submodule.subset_span
  exact ⟨1,funext fun x => by simp only [mul_one]⟩

theorem translate_mem (y : G) (hh : h ∈ orbit f) :
    (fun x => h (x * y)) ∈ orbit f := by
  induction hh using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨z,rfl⟩ := hg
    exact Submodule.subset_span ⟨y*z,funext fun x => by simp only [mul_assoc]⟩
  | zero => exact (orbit f).zero_mem
  | add g h _ _ hg hh => exact (orbit f).add_mem hg hh
  | smul t h _ hh => exact (orbit f).smul_mem t hh

theorem Split.orbit_data (hf : Split a f) :
    FiniteDimensional ℂ (orbit f) ∧ ∀ h ∈ orbit f, IsPoly a h := by
  obtain ⟨J,_,b,c,hb,_,he⟩ := hf
  let B := Submodule.span ℂ (Set.range b)
  have le : orbit f ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    have heq : (fun x => f (x*y)) = ∑ i, c i y • b i := by
      funext x
      simp only [he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (fun x => f (x*y)) ∈ B
    rw [heq]
    exact B.sum_mem fun i _ => B.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have : FiniteDimensional ℂ B := Module.Finite.span_of_finite ℂ (Set.finite_range b)
  refine ⟨Submodule.finiteDimensional_of_le le,?_⟩
  intro h hh
  have hmem := le hh
  clear hh
  induction hmem using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i,rfl⟩ := hg
    exact hb i
  | zero => exact poly_const a 0
  | add g h _ _ hg hh => exact hg.add hh
  | smul t h _ hh => exact (poly_const a t).mul hh

/-- A linear test of the translated polynomial is again polynomial.
The test is extended to the ambient function space only algebraically. -/
theorem test_translate (ha : ∀ i, Split a (fun x => a x i))
    (hf : IsPoly a f) (h : orbit f) (l : orbit f →ₗ[ℂ] ℂ) :
    IsPoly a (fun y => l ⟨fun x => h.val (x * y),translate_mem y h.property⟩) := by
  have hh := (split_of_poly ha hf).orbit_data.2 _ h.property
  obtain ⟨J,_,b,c,_,hc,he⟩ := split_of_poly ha hh
  obtain ⟨L,hL⟩ := l.exists_extend
  have eq (y : G) :
      l ⟨fun x => h.val (x * y),translate_mem y h.property⟩ = ∑ i, c i y * L (b i) := by
    rw [← hL]
    change L (fun x => h.val (x * y)) = _
    have heq : (fun x => h.val (x*y)) = ∑ i, c i y • b i := by
      funext x
      simp only [he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [heq,map_sum]
    simp only [map_smul,smul_eq_mul]
  simp_rw [eq]
  exact poly_sum (fun i y => c i y * L (b i)) fun i => (hc i).mul (poly_const a _)

end ComplexFiberBundle.Geometry.HarmonicMetrics.RegularOrbit
end
