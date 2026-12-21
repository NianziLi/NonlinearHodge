import NonlinearBKNMorphism.Analysis.ChernLu.WindowGeometry

/-!
# Smoothness in holomorphic projection coordinates

These tests quantify over arbitrary holomorphic projection charts.
There is no atlas to supply. They give smooth coefficients in the
smaller charts constructed along a given section.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.HomChart

open Complex Filter Vanishing.Vector
open _root_.NonlinearBKNMorphism.ChernLu.Normal
open scoped ContDiff Topology Manifold

universe u
variable {E W V M X : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace X] [ChartedSpace W X]
    {f : X → M} {s : M → X}

local notation "IE" => 𝓘(ℂ,E)
local notation "IW" => 𝓘(ℂ,W)
local notation "IT" => 𝓘(ℂ,E × V)
local notation "ProdChart" => OpenPartialHomeomorph X (E × V)

/-- Local test in all product charts above a preferred base chart. -/
def OnProducts (W : Type u) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [ChartedSpace W X] (f : X → M) (P : M → ProdChart → Prop) : Prop :=
  ∀ p (e : ProdChart), e.MDifferentiable 𝓘(ℂ,W) IT →
    (∀ t ∈ e.source, f t ∈ (chartAt E p).source ∧ (e t).1 = chartAt E p (f t)) →
    P p e

def pairTest (m : VerticalMetric E W f) (_ : M) (e : ProdChart) : Prop :=
  ∀ a b : V, ContDiffOn ℝ ∞ (fun z => evaluate m (e.symm z)
    (mfderiv IT IW e.symm z (0,a)) (mfderiv IT IW e.symm z (0,b))) e.target

def coordinates (H : X → E →L[ℂ] W) (p : M) (e : ProdChart) (z : E × V) : E →L[ℂ] V :=
  let t := e.symm z
  (ContinuousLinearMap.snd ℂ E V).comp ((mfderiv IW IT e t).comp ((H t).comp (backD p z.1)))

def liftTest (H : X → E →L[ℂ] W) (p : M) (e : ProdChart) : Prop :=
  ContDiffOn ℝ ∞ (coordinates H p e) e.target

def holTest (H : X → E →L[ℂ] W) (p : M) (e : ProdChart) : Prop :=
  DifferentiableOn ℂ (coordinates H p e) e.target

variable (U : Windows M)

theorem OnProducts.test {P : M → ProdChart → Prop} (h : OnProducts W f P) :
    letI := U.charts E
    ∀ C : Slices E W V f s, ∀ p, P p (C.e p) := by
  let _ := U.charts E
  intro C p
  apply h p _ (C.hol p)
  intro t ht
  have hc := C.projection p t ht
  exact ⟨hc.1.1,hc.2⟩

theorem restrict_pair (m : VerticalMetric E W f)
    (h : OnProducts W f (pairTest (V := V) m)) :
    let ε := evaluate m
    letI := U.charts E
    ∀ C : Slices E W V f s, ∀ n : VerticalMetric E W f, evaluate n = ε → C.SmoothMetric n := by
  have hh := h.test (s := s) U
  let _ := U.charts E
  intro _ C n hn p a b
  unfold Slices.pair
  rw [hn]
  exact hh C p a b

theorem restrict_coordinates (H : X → E →L[ℂ] W) (p : M) (e : ProdChart) :
    let A := coordinates H p e
    letI := U.charts E
    coordinates H p e = A := by
  funext z
  simp only [coordinates,restrict_back U p]

theorem restrict_lift (H : X → E →L[ℂ] W) (h : OnProducts W f (liftTest (V := V) H)) :
    letI := U.charts E
    ∀ C : Slices E W V f s, C.SmoothLift H := by
  have hh := h.test (s := s) U
  have he := restrict_coordinates (V := V) U H
  let _ := U.charts E
  intro C p
  change ContDiffOn ℝ ∞ (coordinates H p (C.e p)) (C.e p).target
  rw [he]
  exact hh C p

theorem restrict_hol (H : X → E →L[ℂ] W) (h : OnProducts W f (holTest (V := V) H)) :
    letI := U.charts E
    ∀ C : Slices E W V f s, ∀ p z, z ∈ (C.e p).target → DifferentiableAt ℂ (C.coeff H p) z := by
  have hh := h.test (s := s) U
  have he := restrict_coordinates (V := V) U H
  let _ := U.charts E
  intro C p z hz
  change DifferentiableAt ℂ (coordinates H p (C.e p)) z
  rw [he]
  exact (hh C p).differentiableAt ((C.e p).open_target.mem_nhds hz)

end NonlinearBKNMorphism.ChernLu.HomChart

