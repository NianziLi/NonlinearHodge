import NonlinearBKNMorphism.Analysis.Vanishing.VectorHorizontal

/-!
# Specialization of the nonlinear differentials to a vector bundle

In a holomorphic trivialization, subtract the horizontal lift from the
actual differential of the graph. Taking the two types and applying
the unitary coordinates gives D' and D'' respectively. The vertical
metric from the potential explains the factor two in their energies.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Vector

open Complex ChernLu

variable {E W S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [TopologicalSpace S]
    {V : S → Type*} [∀ s, NormedAddCommGroup (V s)] [∀ s, InnerProductSpace ℂ (V s)]
    {c : OpenPartialHomeomorph S E} [FiniteDimensional ℂ W]

local instance graphReal (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    InnerProductSpace ℝ W := InnerProductSpace.rclikeToReal ℂ W
local instance graphComplete : CompleteSpace W := FiniteDimensional.completeSpace ℂ W

namespace MetricFrame

variable (F : MetricFrame W V c)

local notation "A" => Metric.connection (J F)
local notation "T" => E × W

/-- Vertical coefficient of the graph differential after subtraction
of the horizontal lift. -/
def graphDiff (f : E → W) (x v : E) : W :=
  (fderiv ℝ (fun y => (y,f y)) x v - F.lift (x,f x) v).2

def graphPrime (f : E → W) (x v : E) : W :=
  (2 : ℝ)⁻¹ • (F.graphDiff f x v - I • F.graphDiff f x (I • v))

def graphBar (f : E → W) (x v : E) : W :=
  (2 : ℝ)⁻¹ • (F.graphDiff f x v + I • F.graphDiff f x (I • v))

def lengthSq (p : T) (a : W) : ℝ := F.omega p ![(0,a),I • ((0,a) : T)]

theorem lengthSq_eq {p : E × W} (hp : p.1 ∈ c.target) (a : W) :
    F.lengthSq p a = 2 * ‖F.J p.1 a‖ ^ 2 := by
  rw [lengthSq,F.fiber_metric hp, real_inner_self_eq_norm_sq]
  exact congrArg (fun r : ℝ => 2 * r ^ 2) (F.exists_matrix.choose_spec.1 _ hp a)

variable {f : E → W} {x : E} (hx : x ∈ c.target) (hf : DifferentiableAt ℝ f x)

local notation "z" => (fun y => J F y (f y))

include hx hf in
theorem graphDiff_eq (v : E) : F.J x (F.graphDiff f x v) = differential A z x v := by
  have h : fderiv ℝ (fun y => (y,f y)) x v = (v,fderiv ℝ f x v) :=
    DFunLike.congr_fun ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hf.hasFDerivAt).fderiv v
  have h₁ : F.vertical (x,f x) (v,fderiv ℝ f x v) = differential A z x v := by
    have h₂ := (F.tautological_smooth (p := (x,f x)) hx).differentiableAt (by simp)
    change fderiv ℝ F.tautological (x,f x) (v,fderiv ℝ f x v) + A x v (F.J x (f x)) =
      fderiv ℝ (F.tautological ∘ (fun y => (y,f y))) x v + A x v (F.J x (f x))
    have hg : DifferentiableAt ℝ (fun y => (y,f y)) x := differentiableAt_id.prodMk hf
    rw [fderiv_comp x h₂ hg,ContinuousLinearMap.comp_apply,h]
  rw [← h₁,F.vertical_apply (p := (x,f x)) hx,graphDiff,h]
  simp [lift,add_comm]

include hx hf in
/-- The two type differentials in the unitary gauge. -/
theorem graph_types (v : E) :
    F.J x (F.graphPrime f x v) = prime A z x v ∧
    F.J x (F.graphBar f x v) = bar A z x v := by
  have h (a : W) : F.J x ((2 : ℝ)⁻¹ • a) = (2 : ℝ)⁻¹ • F.J x a :=
    map_smul ((F.J x).restrictScalars ℝ) _ _
  simp only [graphPrime,graphBar,h,map_add,map_sub,map_smul,F.graphDiff_eq hx hf,prime,bar,
    and_self]

include hx hf in
/-- Both induced nonlinear squared lengths are twice the corresponding
squared norms in the original Hermitian bundle. -/
theorem graph_energies (v : E) :
    F.lengthSq (x,f x) (F.graphPrime f x v) = 2 * ‖prime A z x v‖ ^ 2 ∧
    F.lengthSq (x,f x) (F.graphBar f x v) = 2 * ‖bar A z x v‖ ^ 2 := by
  obtain ⟨h₁,h₂⟩ := F.graph_types hx hf v
  simp only [F.lengthSq_eq (p := (x,f x)) hx,h₁,h₂,and_self]

end MetricFrame

end NonlinearBKNMorphism.Vanishing.Vector
