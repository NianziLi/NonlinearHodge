import NonlinearBKNMorphism.Analysis.ChernLu.ProjectionLift
import NonlinearBKNMorphism.Analysis.ChernLu.ExtensionTensor

/-!
# The extension form of the relative tangent sequence

The derivative of the lift is computed on the total space. Its two
covariant arguments transform by the full and base chart derivatives.
The output transforms by the vertical Jacobian. Changing the splitting
adds the Dolbeault differential of their vertical difference.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter Dolbeault NonlinearHodge.PaperGeometry
open _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

universe u
set_option maxHeartbeats 500000

variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem bar_pair {F G U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : U → F} {g : U → G} {z : U} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (r : U) :
    barD (fun y => (f y,g y)) z r = (barD f z r,barD g z r) := by
  rw [barD,(hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv]
  rfl

private theorem derivative_change {P : E × V → E × V} {Q : E × V → E}
    {L K : E × V → E →L[ℂ] V} {z : E × V} {v : E}
    (hp : DifferentiableAt ℂ P z) (hd : DifferentiableAt ℂ (fderiv ℂ P) z)
    (hq : DifferentiableAt ℂ Q z) (hl : DifferentiableAt ℝ L z)
    (hk : DifferentiableAt ℝ K (P z))
    (he : ∀ᶠ y in 𝓝 z, fderiv ℂ P y (v,L y v) = (Q y,K (P y) (Q y))) (r : E × V) :
    fderiv ℂ P z (0,barD L z r v) = (0, barD K (P z) (fderiv ℂ P z r) (Q z)) := by
  have hf : DifferentiableAt ℝ (fun _ => v) z := differentiableAt_const _
  let T := ContinuousLinearMap.restrictScalarsL ℂ E V ℝ ℝ
  have h₁ : DifferentiableAt ℝ (fun y => L y v) z :=
    (T.differentiableAt.comp z hl).clm_apply hf
  have h₂ := hk.comp z (hp.restrictScalars ℝ)
  have h₃ := hq.restrictScalars ℝ
  have h₄ : DifferentiableAt ℝ (fun y => (K ∘ P) y (Q y)) z :=
    (T.differentiableAt.comp z h₂).clm_apply h₃
  have h := barD_congr (f := fun y => fderiv ℂ P y (v,L y v))
    (g := fun y => (Q y,(K ∘ P) y (Q y))) he r
  rw [barD_apply (hd.restrictScalars ℝ) (hf.prodMk h₁),
    barD_eq_zero_of_differentiableAt hd,_root_.zero_apply,zero_add,
    bar_pair hf h₁,barD_apply hl hf,barD_const,map_zero,add_zero,
    bar_pair h₃ h₄,barD_apply h₂ h₃,barD_comp_holomorphic hk hp,
    barD_eq_zero_of_differentiableAt hq,map_zero,add_zero] at h
  exact h

variable [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [ChartedSpace W X]
    {f : X → M} {s : M → X} {H K : X → E →L[ℂ] W}

local notation "IE" => 𝓘(ℂ,E)
local notation "IW" => 𝓘(ℂ,W)
local notation "ProdChart" => OpenPartialHomeomorph X (E × V)
local notation "c" => chartAt E

/-- The local representative ∂̄H in a holomorphic projection chart. -/
def extensionForm (H : X → E →L[ℂ] W) (p : M) (a : ProdChart) (z r : E × V) :=
  barD (coordinates H p a) z r

theorem difference_vertical (hH : Split f H) (hK : Split f K) (t : X) (v : E) :
    df (E := E) (W := W) f t (H t v - K t v) = 0 := by
  rw [map_sub,hH,hK,sub_self]

theorem coordinates_sub (p : M) (a : ProdChart) :
    coordinates (H-K) p a = fun z => coordinates H p a z - coordinates K p a z := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  let D : W →L[ℂ] E × V := mfderiv IW 𝓘(ℂ,E × V) a (a.symm z)
  let L := (ContinuousLinearMap.snd ℂ E V).comp D
  exact map_sub L (H (a.symm z) (backD p z.1 v)) (K (a.symm z) (backD p z.1 v))

theorem extension_antilinear (p : M) (a : ProdChart) (z r : E × V) (c₀ : ℂ) :
    extensionForm H p a z (c₀ • r) = star c₀ • extensionForm H p a z r :=
  barD_smul_dir (coordinates H p a) z c₀ r

theorem Slices.pull_extension (C : Slices E W V f s)
    (hr : Function.RightInverse s f) (hs : C.SmoothLift H)
    (p : M) {x : E} (hx : x ∈ (c p).target) (v : E)
    {ι : Type*} [Fintype ι] (b : ι → E) (j : ι) :
    pulledDefect (C.φ p) (fun i z => C.coeff H p z (b i)) x v j =
      extensionForm H p (C.e p) (C.graph p x) (v,fderiv ℂ (C.φ p) x v) (b j) := by
  have h := ((hs p).contDiffAt ((C.e p).open_target.mem_nhds
    (C.graph_mem hr p hx))).differentiableAt (by simp)
  have he := barD_apply h (differentiableAt_const (b j)) (v,fderiv ℂ (C.φ p) x v)
  rw [barD_const,map_zero,add_zero] at he
  exact he

namespace Adapted

variable {p q : M} {a b : OpenPartialHomeomorph X (E × V)} {z : E × V}
    (A : Adapted W f p a) (B : Adapted W f q b)
    (hH : OnProducts W f (liftTest (V := V) H))

include A hH

theorem smooth (hz : z ∈ a.target) : ContDiffAt ℝ ∞ (coordinates H p a) z :=
  (A.test hH).contDiffAt (a.open_target.mem_nhds hz)

theorem closed (hz : z ∈ a.target) (u v : E × V) :
    barD (fun y => extensionForm H p a y v) z u = barD (fun y => extensionForm H p a y u) z v :=
  barD_comm ((A.smooth hH hz).of_le (by simp)) _ _

theorem difference (hK : OnProducts W f (liftTest (V := V) K)) (hz : z ∈ a.target) (r : E × V) :
    extensionForm H p a z r - extensionForm K p a z r =
      barD (coordinates (H-K) p a) z r := by
  rw [coordinates_sub]
  exact (barD_sub ((A.smooth hH hz).differentiableAt (by simp))
    ((A.smooth hK hz).differentiableAt (by simp)) r).symm

omit hH in
include B in
theorem difference_change [IsManifold 𝓘(ℂ,E) 1 M] (hf : MDifferentiable IW IE f)
    (h₁ : Split f H) (h₂ : Split f K) {t : X}
    (ha : t ∈ a.source) (hb : t ∈ b.source) (v : E) :
    fderiv ℂ (b ∘ a.symm) (a t) (0,coordinates (H-K) p a (a t) v) =
      (0,coordinates (H-K) q b (b t) (fderiv ℂ (c q ∘ (c p).symm) (a t).1 v)) := by
  have h := congrArg₂ (· - ·) (A.change B hf h₁ ha hb v) (A.change B hf h₂ ha hb v)
  rw [← map_sub,Prod.mk_sub_mk,Prod.mk_sub_mk,sub_self,sub_self] at h
  rw [coordinates_sub,coordinates_sub]
  exact h

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,E) 1 M]

include B in
theorem extension_change (hf : MDifferentiable IW IE f) (hL : Split f H)
    {t : X} (ha : t ∈ a.source) (hb : t ∈ b.source) (r : E × V) (v : E) :
    fderiv ℂ (b ∘ a.symm) (a t) (0,extensionForm H p a (a t) r v) =
      (0,extensionForm H q b (b t) (fderiv ℂ (b ∘ a.symm) (a t) r)
        (fderiv ℂ (c q ∘ (c p).symm) (a t).1 v)) := by
  let P := b ∘ a.symm
  let D := c q ∘ (c p).symm
  let Q := fun y : E × V => fderiv ℂ D y.1 v
  have he : P (a t) = b t := congrArg b (a.left_inv ha)
  have hg : ∀ᶠ y in 𝓝 (a t), y ∈ a.target ∧ a.symm y ∈ b.source :=
    (a.isOpen_inter_preimage_symm b.open_source).eventually_mem
      ⟨a.map_source ha,by change a.symm (a t) ∈ b.source; rwa [a.left_inv ha]⟩
  have hp : ∀ᶠ y in 𝓝 (a t), DifferentiableAt ℂ P y := by
    filter_upwards [hg] with y hy
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((B.hol.mdifferentiableAt hy.2).comp y (A.hol.mdifferentiableAt_symm hy.1))
  have hq : ∀ᶠ y in 𝓝 (a t).1, DifferentiableAt ℂ D y := by
    obtain ⟨hx,hy⟩ := A.projection t ha
    rw [hy]
    have hh : (c p).symm (c p (f t)) ∈ (c q).source := by
      rw [(c p).left_inv hx]
      exact (B.projection t hb).1
    filter_upwards [((c p).isOpen_inter_preimage_symm (c q).open_source).eventually_mem
      ⟨(c p).map_source hx,hh⟩] with y h
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((chart_hol q h.2).comp y (symm_hol p h.1))
  have hQ : DifferentiableAt ℂ Q (a t) :=
    ((MultiComplexRegularity.differentiableAt_jacobian hq).comp (a t)
      differentiableAt_fst).clm_apply (differentiableAt_const _)
  have hK : DifferentiableAt ℝ (coordinates H q b) (P (a t)) := by
    rw [he]
    exact (B.smooth hH (b.map_source hb)).differentiableAt (by simp)
  have h₁ := derivative_change (v := v) hp.self_of_nhds
    (MultiComplexRegularity.differentiableAt_jacobian hp) hQ
    ((A.smooth hH (a.map_source ha)).differentiableAt (by simp)) hK
    (by
      filter_upwards [hg] with y hy
      have h := A.change B hf hL (a.map_target hy.1) hy.2 v
      rw [a.right_inv hy.1] at h
      exact h) r
  rw [he] at h₁
  exact h₁

end Adapted
end NonlinearBKNMorphism.ChernLu.HomChart
