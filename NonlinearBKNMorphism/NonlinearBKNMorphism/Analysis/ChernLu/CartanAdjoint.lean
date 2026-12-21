import NonlinearBKNMorphism.Analysis.ChernLu.CartanPair
import Batteries.Tactic.OpenPrivate

/-!
# Second variation along a Cartan plane

On the curve of cosets represented by g(z) with initial velocity
−i(z), the vector field of i(v) is represented by Ad(g(z)⁻¹)i(v).
Its horizontal part has zero first variation, while the derivative
of its vertical part is the bracket. Invariance of B computes the
second variation without differentiating the adjoint action twice.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Filter Coupling.Global Coupling.Associated Semisimple
open scoped Manifold ContDiff InnerProductSpace Topology
open private second_comp from NonlinearBKNMorphism.Analysis.ChernLu.NormalMetric

attribute [local instance] InnerProductSpace.complexToReal

private theorem second_quadratic {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : E →L[ℝ] E →L[ℝ] ℝ)
    {k : V → E} (hk : ContDiffAt ℝ 2 k 0) (h₀ : k 0 = 0) (c : ℝ) (u : V) :
    second (fun z => c - B (k z) (k z)) 0 u =
      -2 * B (fderiv ℝ k 0 u) (fderiv ℝ k 0 u) := by
  let q := fun y : E => c - B y y
  have hd (y v : E) : fderiv ℝ q y v = -(B y v + B v y) := by
    have h := (hasFDerivAt_const c y (𝕜 := ℝ)).sub
      (B.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) (x := y)))
    have hs : fderiv ℝ q y v = 0 - (B y v + B v y) := DFunLike.congr_fun h.fderiv v
    exact hs.trans (zero_sub _)
  have hq : ContDiffAt ℝ 2 q (k 0) :=
    contDiffAt_const.sub (B.contDiff.contDiffAt.clm_apply contDiffAt_id)
  have hf : fderiv ℝ q (k 0) = 0 := by
    ext v
    rw [h₀,hd]
    simp
  change second (q ∘ k) 0 u = _
  rw [second_comp hq hk hf,h₀]
  let v := dir k u 0
  have he : dir q v = (-(B.flip v + B v) : E →L[ℝ] ℝ) := funext fun y => hd y v
  change fderiv ℝ (dir q v) 0 v = -2 * B v v
  rw [he,ContinuousLinearMap.fderiv,neg_apply,add_apply,ContinuousLinearMap.flip_apply]
  ring

namespace CartanPair

variable {G E V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {p : E →L[ℝ] V} (A : CartanPair G p)

local notation "L" => Semisimple.bracket G E
local notation "e" => chartAt E (1 : G)

def path (z : V) : G := (e).symm (e 1 - A.i z)

theorem path_zero : A.path 0 = 1 := by
  rw [path,map_zero,sub_zero,(e).left_inv (mem_chart_source _ _)]

theorem path_smooth : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ A.path 0 := by
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e).symm (e 1 - A.i 0) := by
    rw [map_zero,sub_zero]
    exact (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := (1:G))).contMDiffAt
      ((e).open_target.mem_nhds ((e).map_source (mem_chart_source _ _)))
  exact hc.comp (f := fun z => e 1 - A.i z) 0
    (contDiffAt_const.sub A.i.contDiff.contDiffAt).contMDiffAt

set_option maxHeartbeats 750000 in
theorem path_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : G → W} (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,W) f 1) (v : V) :
    fderiv ℝ (f ∘ A.path) 0 v = -D E W f 1 (A.i v) := by
  have h : DifferentiableAt ℝ (f ∘ (e).symm) (e 1 - A.i 0) := by
    rw [map_zero,sub_zero]
    exact mdifferentiableAt_iff_differentiableAt.mp
      (MDifferentiableAt.comp (e 1)
        (by rw [(e).left_inv (mem_chart_source _ _)]; exact hf)
        ((mdifferentiable_chart (I := 𝓘(ℝ,E)) (1:G)).symm.mdifferentiableAt
          ((e).map_source (mem_chart_source _ _))))
  have hs : HasFDerivAt (fun z => e 1 - A.i z) (0 - A.i) 0 :=
    (hasFDerivAt_const (e 1) (0 : V) (𝕜 := ℝ)).sub A.i.hasFDerivAt
  change fderiv ℝ ((f ∘ (e).symm) ∘ (fun z => e 1 - A.i z)) 0 v = _
  rw [fderiv_comp 0 h hs.differentiableAt,hs.fderiv,ContinuousLinearMap.comp_apply,
    map_zero,sub_zero,zero_sub,neg_apply,map_neg,coord_deriv hf]
  rfl

def transported (v z : V) : E := adjoint E (A.path z)⁻¹ (A.i v)

theorem transported_zero (v : V) : A.transported v 0 = A.i v := by
  rw [transported,A.path_zero,inv_one,adjoint_one_apply]

theorem transported_smooth (v : V) : ContDiffAt ℝ 2 (A.transported v) 0 :=
  (contMDiffAt_iff_contDiffAt.mp
    (((smooth_adjoint_apply (K := G) (A.i v)) _).comp 0 A.path_smooth.inv)).of_le (by simp)

theorem transported_deriv (v u : V) :
    fderiv ℝ (A.transported v) 0 u = L (A.i u) (A.i v) := by
  let T := fun z => adjoint E (A.path z)
  have hs : ContDiffAt ℝ ∞ T 0 := by
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro b
    exact (contMDiffAt_iff_contDiffAt.mp
      (((smooth_adjoint_apply (K := G) b) _).comp 0 A.path_smooth)).contDiffWithinAt
  have h := (hs.differentiableAt (by simp)).hasFDerivAt
  have hd := ((A.transported_smooth v).differentiableAt (by norm_num)).hasFDerivAt
  have h₁ : fderiv ℝ (fun z => T z (A.transported v z)) 0 u =
      T 0 (fderiv ℝ (A.transported v) 0 u) +
        fderiv ℝ (fun z => T z (A.transported v 0)) 0 u := by
    erw [(h.clm_apply hd).fderiv,(h.clm_apply (hasFDerivAt_const (A.transported v 0) 0)).fderiv]
    simp
  have he : (fun z => T z (A.transported v z)) = fun _ => A.i v := by
    funext z
    unfold T transported
    rw [← adjoint_mul_apply,mul_inv_cancel,adjoint_one_apply]
  have hb : fderiv ℝ (fun z => T z (A.i v)) 0 u = -L (A.i u) (A.i v) := by
    rw [bracket_apply]
    exact A.path_deriv ((smooth_adjoint_apply (K := G) (A.i v)).mdifferentiable (by simp) 1) u
  have ht (b : E) : T 0 b = b := by rw [show T 0 b = adjoint E (A.path 0) b from rfl,
    A.path_zero,adjoint_one_apply]
  rw [he,fderiv_const_apply,ht,A.transported_zero,hb,← sub_eq_add_neg] at h₁
  exact sub_eq_zero.mp h₁.symm

theorem gram_deriv (v w : V) :
    fderiv ℝ (fun z => ⟪p (A.transported v z),p (A.transported w z)⟫_ℂ) 0 = 0 := by
  have hd (v : V) : DifferentiableAt ℝ (p ∘ A.transported v) 0 :=
    p.differentiableAt.comp _ ((A.transported_smooth v).differentiableAt (by norm_num))
  have he (v u : V) : fderiv ℝ (p ∘ A.transported v) 0 u = 0 := by
    rw [fderiv_comp 0 p.differentiableAt ((A.transported_smooth v).differentiableAt (by norm_num)),
      p.fderiv,ContinuousLinearMap.comp_apply,A.transported_deriv,A.odd]
  ext1 u
  change fderiv ℝ (fun z => ⟪(p ∘ A.transported v) z,(p ∘ A.transported w) z⟫_ℂ) 0 u = 0
  rw [fderiv_inner_apply ℂ (hd v) (hd w),he,he,inner_zero_right,inner_zero_left,zero_add]

def verticalPart (v z : V) : E := A.transported v z - A.i (p (A.transported v z))

theorem verticalPart_deriv (v u : V) :
    fderiv ℝ (A.verticalPart v) 0 u = L (A.i u) (A.i v) := by
  let Q := ContinuousLinearMap.id ℝ E - A.i.comp p
  change fderiv ℝ (Q ∘ A.transported v) 0 u = _
  rw [fderiv_comp 0 Q.differentiableAt ((A.transported_smooth v).differentiableAt (by norm_num)),
    Q.fderiv,ContinuousLinearMap.comp_apply,A.transported_deriv]
  simp only [Q,sub_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,
    A.odd,map_zero,sub_zero]

theorem norm_formula (v z : V) :
    (⟪p (A.transported v z),p (A.transported v z)⟫_ℂ).re =
      A.B (A.i v) (A.i v) - A.B (A.verticalPart v z) (A.verticalPart v z) := by
  let t := A.transported v z
  have hi : A.B t t = A.B (A.i v) (A.i v) := A.invariant (A.path z)⁻¹ _ _
  have hh : A.B (A.i (p t)) t = (⟪p t,p t⟫_ℂ).re := by
    rw [A.metric,real_inner_eq_re_inner ℂ]
    rfl
  have ht : A.B (A.i (p t)) (A.i (p t)) = A.B (A.i (p t)) t := by
    rw [A.metric,A.metric,A.right]
  change (⟪p t,p t⟫_ℂ).re = A.B (A.i v) (A.i v) - A.B (t - A.i (p t)) (t - A.i (p t))
  rw [map_sub A.B,sub_apply,map_sub,map_sub,hi,A.symmetric t,ht,hh]
  ring

theorem norm_second (v u : V) :
    second (fun z => (⟪p (A.transported v z),p (A.transported v z)⟫_ℂ).re) 0 u =
      -2 * A.B (L (A.i u) (A.i v)) (L (A.i u) (A.i v)) := by
  have he := funext (A.norm_formula v)
  have hk : ContDiffAt ℝ 2 (A.verticalPart v) 0 :=
    (A.transported_smooth v).sub ((A.i.comp p).contDiff.contDiffAt.comp 0
      (A.transported_smooth v))
  have h₀ : A.verticalPart v 0 = 0 := by
    rw [verticalPart,A.transported_zero,A.right,sub_self]
  rw [he,second_quadratic A.B hk h₀,A.verticalPart_deriv]

theorem norm_plane [FiniteDimensional ℂ V] (hd : Closed G p) (v : V) :
    let h := fun z => (⟪p (A.transported v z),p (A.transported v z)⟫_ℂ).re
    (second h 0 v + second h 0 (Complex.I • v)) / 2 = 2 * (A.tensor hd).K v v := by
  have hh : L (A.i v) (A.i v) = 0 := by
    have h : (2:ℝ) • L (A.i v) (A.i v) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (anti_bracket _ _)
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  dsimp only
  rw [A.norm_second,A.norm_second,hh,map_zero,A.holomorphic]
  ring

end CartanPair
end NonlinearBKNMorphism.ChernLu.Normal
