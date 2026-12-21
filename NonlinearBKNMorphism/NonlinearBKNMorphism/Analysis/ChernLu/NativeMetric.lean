import NonlinearBKNMorphism.Analysis.ChernLu.GraphOverlap
import NonlinearBKNMorphism.Analysis.ChernLu.NativeTransform

/-!
# The relative tangent metric and the section graph

The input metric lives on the kernel of the differential of the
projection. Its coefficients are pulled back along the actual inverse
chart differentials. Smoothness of the metric and splitting is tested
in ordinary local coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

universe u
set_option maxHeartbeats 400000

variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) 1 M]
    [TopologicalSpace X] [ChartedSpace W X]
    {f : X → M} {s : M → X}

local notation "IW" => 𝓘(ℂ,W)
local notation "IE" => 𝓘(ℂ,E)
local notation "base" => chartAt E

abbrev Kernel (E W : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [ChartedSpace E M] [ChartedSpace W X] (f : X → M) (t : X) :=
  ↥(LinearMap.ker (df (E := E) (W := W) f t).toLinearMap)

/-- Positive Hermitian pairings on the actual vertical tangent spaces. -/
abbrev VerticalMetric (E W : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [ChartedSpace E M] [ChartedSpace W X] (f : X → M) :=
  ∀ t, Graphs.Hermitian (Kernel E W f t)
    (ContinuousLinearMap.lsmul ℝ ℂ (E := Kernel E W f t) I).toLinearMap

open scoped Classical in
def evaluate (m : VerticalMetric E W f) (t : X) (a b : W) : ℂ :=
  if ha : df (E := E) (W := W) f t a = 0 then
    if hb : df (E := E) (W := W) f t b = 0 then (m t).form ⟨a,ha⟩ ⟨b,hb⟩ else 0
  else 0

namespace Slices

variable (C : Slices E W V f s) (m : VerticalMetric E W f)
    (hf : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) f) (hs : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,W) s)
    (hr : Function.RightInverse s f) (H : X → E →L[ℂ] W)

def pair (p : M) (z : E × V) (a b : V) : ℂ :=
  evaluate m ((C.e p).symm z) (C.along p z a) (C.along p z b)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
include hf in
theorem positive {p : M} {z : E × V} (hz : z ∈ (C.e p).target) :
    ∃ G : Form V, ∀ a b, G.form a b = C.pair m p z a b := by
  let t := (C.e p).symm z
  let L : V →ₗ[ℂ] Kernel E W f t :=
    (C.along p z).toLinearMap.codRestrict _ (fun a => C.vertical hf hz a)
  have hL (a : V) (ha : a ≠ 0) : L a ≠ 0 := by
    intro h
    have hh : C.along p z a = 0 := congrArg Subtype.val h
    have hv := C.right hz (0,a)
    change C.forward p _ (C.along p z a) = _ at hv
    rw [hh,map_zero] at hv
    exact ha (congrArg Prod.snd hv.symm)
  refine ⟨{ form := (m t).form.compl₁₂ (L.restrictScalars ℝ) (L.restrictScalars ℝ)
            linear_I := ?_
            symm := fun a b => (m t).symm (L a) (L b)
            pos := fun a ha => (m t).pos _ (hL a ha) }, ?_⟩
  · intro a b
    change (m t).form (L a) (L (I • b)) = _
    rw [map_smul]
    exact (m t).linear_I _ _
  intro a b
  unfold pair evaluate
  rw [dite_eq_left (C.vertical hf hz a),dite_eq_left (C.vertical hf hz b)]
  rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
include hf in
theorem change_pair {p q : M} {t : X} (hp : t ∈ (C.e p).source)
    (hq : t ∈ (C.e q).source) (a b : V) :
    C.pair m p (C.e p t) a b = C.pair m q (C.e q t)
      (fderiv ℂ (C.change p q) (C.e p t) (0,a)) (fderiv ℂ (C.change p q) (C.e p t) (0,b)) := by
  rw [pair,pair,(C.e p).left_inv hp,(C.e q).left_inv hq,
    C.change_vertical hf hp hq,C.change_vertical hf hp hq]

def SmoothMetric : Prop := ∀ p a b, ContDiffOn ℝ ∞ (fun z => C.pair m p z a b) (C.e p).target

def SmoothLift : Prop := ∀ p, ContDiffOn ℝ ∞ (C.coeff H p) (C.e p).target

variable (hm : C.SmoothMetric m) (hH : C.SmoothLift H)

def graphData (hf : MDifferentiable 𝓘(ℂ,W) 𝓘(ℂ,E) f) (hs : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,W) s)
    (hr : Function.RightInverse s f) (hm : C.SmoothMetric m) (hH : C.SmoothLift H) :
    Graph E M V where
  domain p := (C.e p).target
  opened p := (C.e p).open_target
  φ := C.φ
  H := C.coeff H
  metric p := ⟨C.pair m p, fun _ hz => C.positive m hf hz, hm p⟩
  image p _ hx := C.graph_mem hr p hx
  hol p _ hx := (C.φ_hol hs p).contDiffAt ((base p).open_target.mem_nhds hx)
  smooth p _ hz := (hH p).contDiffAt ((C.e p).open_target.mem_nhds hz)

theorem compatible (hL : Split f H) : (C.graphData m H hf hs hr hm hH).Compatible := by
  intro p q hp
  refine ⟨C.change p q,?_⟩
  filter_upwards [in_target p,(near_center p).eventually ((base q).open_source.mem_nhds hp)]
    with x hx hq
  let t := s ((base p).symm x)
  have h₁ : t ∈ (C.e p).source := C.image p _ ((base p).map_target hx)
  have h₂ : t ∈ (C.e q).source := C.image q _ hq
  have hx' : base p (f t) = x := by rw [show f t = _ from hr _, (base p).right_inv hx]
  let y := Frame.transition (base q) p x
  have hy : y ∈ (base q).target := (base q).map_source hq
  have hy' : C.graph q y = C.e q t := by
    rw [C.graph_eq hr q hy]
    exact congrArg (fun b => C.e q (s b)) ((base q).left_inv hq)
  constructor
  · change ContDiffAt ℂ 2 (C.change p q) (C.graph p x)
    exact (C.change_hol p q (C.graph_mem hr p hx) (by rw [C.graph_inv hr p hx]; exact h₂)).of_le
      (by simp)
  · change (C.e q ((C.e p).symm (C.graph p x))).2 = (C.graph q y).2
    rw [C.graph_inv hr p hx,hy']
  · intro v
    change fderiv ℂ (C.change p q) (C.graph p x) (v,C.coeff H p (C.graph p x) v) =
      C.coeff H q (C.graph q y) (fderiv ℂ (base q ∘ (base p).symm) x v)
    rw [C.graph_eq hr p hx,hy']
    have h := C.change_lift hf hL h₁ h₂ v
    rw [hx'] at h
    exact h
  intro a b
  change C.pair m p (C.graph p x) a b = C.pair m q (C.graph q y)
    (fderiv ℂ (C.change p q) (C.graph p x) (0,a))
    (fderiv ℂ (C.change p q) (C.graph p x) (0,b))
  rw [C.graph_eq hr p hx,hy']
  exact C.change_pair m hf h₁ h₂ a b

end Slices
end NonlinearBKNMorphism.ChernLu.HomChart

