import NonlinearBKNMorphism.Geometry.Graphs.Unitary
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth unitary coordinates for a family of Hermitian forms

For the charts in Theorem 4.28, use the same ordered basis at every
parameter. Gram-Schmidt gives a frame for the varying Hermitian form.
The recursion and the two finite expansion formulas give smoothness
in the original topology, jointly in the parameter and the vector.
-/

noncomputable section
open scoped ContDiff Topology
open InnerProductSpace Filter
namespace NonlinearBKNMorphism.HarmonicMetric

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]

namespace UnitaryGauge

private abbrev Form (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Graphs.Hermitian E (ContinuousLinearMap.lsmul ℝ ℂ (E := E) Complex.I).toLinearMap

variable {n : ℕ}

private structure Frame {E : Type*} [AddCommGroup E] [Module ℂ E]
    (b : Module.Basis (Fin n) ℂ E) (g : E → E → ℂ) where
  v : Fin n → E
  r : Fin n → ℂ
  e : Fin n → E
  nonzero : ∀ i, v i ≠ 0
  length : ∀ i, r i = (Real.sqrt (g (v i) (v i)).re : ℂ)
  step : ∀ i, v i = b i - ∑ j ∈ Finset.Iio i,
    (g (v j) (b i) / (r j)^2) • v j
  normalized : ∀ i, e i = (r i)⁻¹ • v i
  coord : E ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n)
  isometry : ∀ a c, inner ℂ (coord a) (coord c) = g a c
  forward : ∀ a i, coord a i = g (e i) a
  backward : ∀ x, coord.symm x = ∑ i, x i • e i

omit [FiniteDimensional ℝ E] in
private theorem mul_right (H : Form E) (a b : E) (z : ℂ) :
    H.form a (z • b) = z * H.form a b := by
  have hb : z • b = z.re • b + z.im • (Complex.I • b) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul z.im, smul_smul, ← add_smul,
      Complex.re_add_im]
  have hI : H.form a (Complex.I • b) = Complex.I * H.form a b := H.linear_I a b
  rw [hb, map_add, map_smul, map_smul, hI, Complex.real_smul, Complex.real_smul,
    ← mul_assoc, ← add_mul, Complex.re_add_im]

set_option maxHeartbeats 800000 in
private theorem frame_exists (b : Module.Basis (Fin n) ℂ E) (H : Form E) :
    Nonempty (Frame b fun a c => H.form a c) := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let modE : Module ℂ E := inferInstance
  let core : InnerProductSpace.Core ℂ E :=
    { inner := fun x y => H.form x y
      conj_inner_symm := fun x y => (H.symm x y).symm
      re_inner_nonneg := by
        intro x
        change 0 ≤ (H.form x x).re
        by_cases h : x = 0
        · simp [h]
        · exact (H.pos x h).le
      add_left := by
        intro x y z
        exact LinearMap.congr_fun (map_add H.form x y) z
      smul_left := by
        intro x y z
        change H.form (z • x) y = star z * H.form x y
        rw [H.symm, mul_right, star_mul, mul_comm, ← H.symm]
      definite := by
        intro x hx
        by_contra h
        have hp := H.pos x h
        rw [show H.form x x = 0 from hx, Complex.zero_re] at hp
        exact lt_irrefl _ hp }
  let _ : NormedAddCommGroup E := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : Module ℂ E := modE
  let _ : InnerProductSpace ℂ E := InnerProductSpace.ofCore core.toCore
  let d := Module.finrank_eq_card_basis b
  let u := gramSchmidtOrthonormalBasis d b
  have he (i : Fin n) : u i = gramSchmidtNormed ℂ b i :=
    gramSchmidtOrthonormalBasis_apply d
      ((gramSchmidtNormed_orthonormal b.linearIndependent).ne_zero i)
  refine ⟨⟨gramSchmidt ℂ b, (fun i => (‖gramSchmidt ℂ b i‖ : ℂ)), u,
    (fun i => gramSchmidt_ne_zero i b.linearIndependent), ?_, ?_, ?_, u.repr.toLinearEquiv,
    (fun a c => u.repr.inner_map_map a c), (fun a i => u.repr_apply_apply a i),
    (fun x => (u.sum_repr_symm x).symm)⟩⟩
  · intro i
    exact congrArg Complex.ofReal (norm_eq_sqrt_re_inner (𝕜 := ℂ) (gramSchmidt ℂ b i))
  · intro i
    exact eq_sub_of_add_eq (gramSchmidt_def'' ℂ b i).symm
  · exact he

private theorem smooth_apply {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : D} {f : D → E →ₗ[ℝ] ℂ} {v : D → E}
    (hf : ∀ a, ContDiffAt ℝ ∞ (fun x => f x a) p) (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (fun x => f x (v x)) p := by
  let d := Module.finBasis ℝ E
  have he : (fun x => f x (v x)) =
      fun x => ∑ i, d.repr (v x) i • f x (d i) := by
    funext x
    calc
      f x (v x) = f x (∑ i, d.repr (v x) i • d i) := congrArg (f x) (d.sum_repr _).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  rw [he]
  apply ContDiffAt.sum
  intro i _
  exact (((LinearMap.toContinuousLinearMap (d.coord i)).contDiff.contDiffAt.comp p hv).smul
    (hf (d i)))

private theorem smooth_pair {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : D} {H : D → Form E} {v w : D → E}
    (hH : ∀ a b, ContDiffAt ℝ ∞ (fun x => (H x).form a b) p)
    (hv : ContDiffAt ℝ ∞ v p) (hw : ContDiffAt ℝ ∞ w p) :
    ContDiffAt ℝ ∞ (fun x => (H x).form (v x) (w x)) p :=
  smooth_apply (f := fun x => (H x).form (v x))
    (fun b => smooth_apply (f := fun x => (H x).form.flip b) (fun a => hH a b) hv) hw

variable {H : B → Form E} {b : Module.Basis (Fin n) ℂ E}
    (F : ∀ t, Frame b (fun a c => (H t).form a c)) {p : B}
    (hH : ∀ a c, ContDiffAt ℝ ∞ (fun t => (H t).form a c) p)

omit [FiniteDimensional ℝ E] [NormedAddCommGroup B] [NormedSpace ℂ B] in
private theorem length_ne (p : B) (i : Fin n) : (F p).r i ≠ 0 := by
  rw [(F p).length]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    ((H p).pos _ ((F p).nonzero i))).ne'

include hH in
private theorem smooth_length (i : Fin n) (hi : ContDiffAt ℝ ∞ (fun t => (F t).v i) p) :
    ContDiffAt ℝ ∞ (fun t => (F t).r i) p := by
  have h := smooth_pair hH hi hi
  have hr := Complex.reCLM.contDiff.contDiffAt.comp p h
  have hs := hr.sqrt ((H p).pos _ ((F p).nonzero i)).ne'
  simp_rw [Frame.length]
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp p hs

include hH in
private theorem smooth_step (i : Fin n) :
    ContDiffAt ℝ ∞ (fun t => (F t).v i) p := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he : (fun t => (F t).v i) =
        fun t => b i - ∑ j ∈ Finset.Iio i,
          ((H t).form ((F t).v j) (b i) / ((F t).r j)^2) • (F t).v j :=
      funext fun t => (F t).step i
    rw [he]
    refine contDiffAt_const.sub (ContDiffAt.sum ?_)
    intro j hj
    have hv := ih j (Finset.mem_Iio.mp hj)
    have hr := smooth_length F hH j hv
    simp only [div_eq_mul_inv, pow_two]
    exact ((smooth_pair hH hv (contDiffAt_const (c := b i))).mul
      ((hr.mul hr).inv (mul_ne_zero (length_ne F p j) (length_ne F p j)))).smul hv

include hH in
private theorem smooth_frame (i : Fin n) :
    ContDiffAt ℝ ∞ (fun t => (F t).e i) p := by
  have hv := smooth_step F hH i
  have hr := smooth_length F hH i hv
  simp_rw [Frame.normalized]
  exact (hr.inv (length_ne F p i)).smul hv

variable (d : OrthonormalBasis (Fin n) ℂ E)

private def gauge (x : B) : E ≃ₗ[ℂ] E :=
  ((F x).coord).trans d.repr.symm.toLinearEquiv

omit [FiniteDimensional ℝ E] [NormedAddCommGroup B] [NormedSpace ℂ B] in
private theorem gauge_inner (x : B) (a c : E) :
    inner ℂ (gauge F d x a) (gauge F d x c) = (H x).form a c :=
  (d.repr.symm.inner_map_map ((F x).coord a) ((F x).coord c)).trans
    ((F x).isometry a c)

private theorem smooth_forward (x : B × E)
    (h : ∀ a c, ContDiffAt ℝ ∞ (fun t => (H t).form a c) x.1) :
    ContDiffAt ℝ ∞ (fun y : B × E => gauge F d y.1 y.2) x := by
  have he : (fun y : B × E => gauge F d y.1 y.2) =
      fun y => ∑ i, (H y.1).form ((F y.1).e i) y.2 • d i := by
    funext y
    change d.repr.symm ((F y.1).coord y.2) = _
    rw [← d.sum_repr_symm]
    simp_rw [Frame.forward]
  rw [he]
  apply ContDiffAt.sum
  intro i _
  exact (smooth_pair (H := fun y : B × E => H y.1)
    (fun a c => (h a c).comp x contDiffAt_fst)
    ((smooth_frame F h i).comp x contDiffAt_fst) contDiffAt_snd).smul contDiffAt_const

private theorem smooth_backward (x : B × E)
    (h : ∀ a c, ContDiffAt ℝ ∞ (fun t => (H t).form a c) x.1) :
    ContDiffAt ℝ ∞ (fun y : B × E => (gauge F d y.1).symm y.2) x := by
  have he : (fun y : B × E => (gauge F d y.1).symm y.2) =
      fun y => ∑ i, inner ℂ (d i) y.2 • (F y.1).e i := by
    funext y
    change (F y.1).coord.symm (d.repr y.2) = _
    rw [(F y.1).backward]
    simp_rw [d.repr_apply_apply]
  rw [he]
  apply ContDiffAt.sum
  intro i _
  exact (ContDiffAt.inner ℂ (contDiffAt_const (c := d i)) contDiffAt_snd).smul
    ((smooth_frame F h i).comp x contDiffAt_fst)

end UnitaryGauge

open UnitaryGauge in
/-- Smooth unitary coordinates on a fixed vector space with a smooth family
of Hermitian forms. Smoothness of the pairings on fixed vectors suffices.
No regularity or positivity off the open parameter set is required. -/
theorem exists_unitaryGauge {U : Set B} (hU : IsOpen U) (g : B → E → E → ℂ)
    (hg : ∀ t ∈ U, ∃ H : Graphs.Hermitian E
      (ContinuousLinearMap.lsmul ℝ ℂ (E := E) Complex.I).toLinearMap,
        ∀ a b, H.form a b = g t a b)
    (hs : ∀ a b, ContDiffOn ℝ ∞ (fun t => g t a b) U) :
    ∃ F : B → E ≃ₗ[ℂ] E, (∀ t ∈ U, ∀ a b, inner ℂ (F t a) (F t b) = g t a b) ∧
      (∀ p : B × E, p.1 ∈ U → ContDiffAt ℝ ∞ (fun y : B × E => F y.1 y.2) p) ∧
      (∀ p : B × E, p.1 ∈ U → ContDiffAt ℝ ∞ (fun y : B × E => (F y.1).symm y.2) p) := by
  classical
  by_cases h : U.Nonempty
  case neg =>
    exact ⟨fun _ => LinearEquiv.refl ℂ E, fun x hx => (h ⟨x,hx⟩).elim,
      fun p hp => (h ⟨p.1,hp⟩).elim, fun p hp => (h ⟨p.1,hp⟩).elim⟩
  obtain ⟨q,hq⟩ := h
  have hex (t : B) : ∃ H : Form E, t ∈ U → ∀ a b, H.form a b = g t a b := by
    by_cases ht : t ∈ U
    · exact ⟨(hg t ht).choose, fun _ => (hg t ht).choose_spec⟩
    · exact ⟨(hg q hq).choose, fun h => (ht h).elim⟩
  choose H hH using hex
  have smooth (x : B) (hx : x ∈ U) (a c : E) :
      ContDiffAt ℝ ∞ (fun t => (H t).form a c) x := by
    refine ((hs a c).contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with t ht using hH t ht a c
  let _ : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let d := stdOrthonormalBasis ℂ E
  let F := fun t => Classical.choice (frame_exists d.toBasis (H t))
  exact ⟨gauge F d, fun t ht a c => (gauge_inner F d t a c).trans (hH t ht a c),
    fun p hp => smooth_forward F d p (smooth p.1 hp),
    fun p hp => smooth_backward F d p (smooth p.1 hp)⟩

end NonlinearBKNMorphism.HarmonicMetric
