import NonlinearBKNMorphism.Analysis.Bochner.Operators
import NonlinearBKNMorphism.Geometry.ComplexBundles.SmoothProductCoordinates
import Mathlib.Topology.FiberBundle.Constructions

/-!
# Continuity of the ambient and vertical pairings

Continuity of a two-form is tested on the Whitney sum of two copies of
the tangent bundle. The vertical complex structure in Definition 2.1
acts on smooth germs. A finite expansion in the vertical product frame
shows that it acts continuously on arbitrary continuous families as well.
The relative two-form in Definition 4.2 is treated using its smooth
product coefficients.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Bundle Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.ComplexBundles
open NonlinearBKNMorphism.Sections

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]

local notation "IX" => 𝓘(ℝ, B × V)
local notation "TX" => TangentBundle IX X
local notation "Pair" => TotalSpace ((B × V) × (B × V))
  ((fun x : X => TangentSpace IX x) ×ᵇ (fun x : X => TangentSpace IX x))

/-- Joint continuity of the total-space two-form on pairs based at the same point. -/
def ContinuousForm (W : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ) : Prop :=
  Continuous (fun p : Pair => W p.1 p.2.1 p.2.2)

variable {T : Type*} [TopologicalSpace T] {a : T → X} {t : T}

theorem ContinuousForm.eval {W : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ}
    (h : ContinuousForm W) {r q : (p : T) → RealT B V (a p)}
    (hr : ContinuousAt (fun p => (⟨a p, r p⟩ : TX)) t)
    (hq : ContinuousAt (fun p => (⟨a p, q p⟩ : TX)) t) :
    ContinuousAt (fun p => W (a p) (r p) (q p)) t := by
  have hp : ContinuousAt (fun p => (⟨a p, r p, q p⟩ : Pair)) t := by
    rw [(FiberBundle.Prod.isInducing_diag _ _ _ _).continuousAt_iff]
    exact hr.prodMk hq
  exact ContinuousAt.comp (f := fun p => (⟨a p, r p, q p⟩ : Pair)) (Continuous.continuousAt h) hp

private theorem chart_eval (x y : X) (hy : y ∈ (chartAt (B × V) x).source)
    (b : RealT B V y) :
    (trivializationAt (B × V) (TangentSpace IX) x (⟨y, b⟩ : TX)).2 = chartD B V x y b := by
  have hm : y ∈ (trivializationAt (B × V) (TangentSpace IX) x).baseSet := hy
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hm,
    TangentBundle.continuousLinearMapAt_trivializationAt hy]
  rfl

theorem continuousAt_tangent_iff {r : (p : T) → RealT B V (a p)}
    (ha : ContinuousAt a t) :
    ContinuousAt (fun p => (⟨a p, r p⟩ : TX)) t ↔
    ContinuousAt (fun p => chartD B V (a t) (a p) (r p)) t := by
  rw [FiberBundle.continuousAt_totalSpace, and_iff_right ha]
  have he : (fun p => (trivializationAt (B × V) (TangentSpace IX) (a t)
      (⟨a p, r p⟩ : TX)).2) =ᶠ[𝓝 t] (fun p => chartD B V (a t) (a p) (r p)) := by
    filter_upwards [ha.preimage_mem_nhds
      ((chartAt (B × V) (a t)).open_source.mem_nhds (mem_chart_source _ _))] with p hp
    exact chart_eval (a t) (a p) hp _
  exact ⟨fun h => h.congr_of_eventuallyEq he.symm, fun h => h.congr_of_eventuallyEq he⟩

private theorem continuousAt_velocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : X → E} (hc : ContMDiffAt IX 𝓘(ℝ, E) ∞ c (a t))
    {r : (p : T) → RealT B V (a p)}
    (hr : ContinuousAt (fun p => (⟨a p, r p⟩ : TX)) t) :
    ContinuousAt (fun p => (mfderiv IX 𝓘(ℝ, E) c (a p) (r p) : E)) t := by
  have h := (hc.continuousAt_tangentMap (x₀ := ⟨a t, r t⟩) (by simp)).comp (f := fun p => (⟨a p, r p⟩ : TX)) hr
  have k := (FiberBundle.continuousAt_totalSpace E _).mp h
  simpa only [trivializationAt_model_space_apply] using! k.2

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [FiniteDimensional ℝ V] [T2Space X] [SecondCountableTopology X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

private theorem vertical_coords (p : ProductPatch P) {x : X} (hx : x ∈ p.c.source)
    (r : verticalSpace B V P.f x) :
    p.vertLift x ((mfderiv IX IX p.c x r.val : B × V).2) = r := by
  obtain ⟨b, rfl⟩ := (p.vertLift_bijective hx).2 r
  have h : p.c ∘ p.c.symm =ᶠ[𝓝 (p.c x)] id := by
    filter_upwards [p.c.open_target.mem_nhds (p.c.map_source hx)] with y hy
    exact p.c.right_inv hy
  have hd := p.forward.contMDiffAt (p.c.open_source.mem_nhds hx)
  have hg := p.backward.contMDiffAt (p.c.open_target.mem_nhds (p.c.map_source hx))
  have hf : ContMDiffAt IX IX ∞ p.c (p.c.symm (p.c x)) := by rw [p.c.left_inv hx]; exact hd
  have he := h.mfderiv_eq (I := IX) (I' := IX)
  rw [mfderiv_comp _ (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    p.c.left_inv hx, mfderiv_id] at he
  rw [p.vertLift_val hx]
  exact congrArg (fun z : B × V => p.vertLift x z.2) (DFunLike.congr_fun he (0,b))

/-- A smooth vertical endomorphism defined by its action on germs can
be evaluated on a continuous family with an arbitrary parameter space. -/
theorem continuousAt_verticalJ (P : ComplexFiberBundleOver B V X S Y)
    {r : (p : T) → verticalSpace B V P.f (a p)}
    (hr : ContinuousAt (fun p => (⟨a p, (r p).val⟩ : TX)) t) :
    ContinuousAt (fun p => (⟨a p, (P.J (a p) (r p)).val⟩ : TX)) t := by
  have ha : ContinuousAt a t := ((FiberBundle.continuousAt_totalSpace _ _).mp hr).1
  obtain ⟨p,hp⟩ := ProductPatch.existsAt P (a t)
  let b := Module.finBasis ℝ V
  let v (z : T) := (mfderiv IX IX p.c (a z) (r z).val : B × V).2
  have hv : ContinuousAt v t :=
    (continuousAt_velocity (p.forward.contMDiffAt (p.c.open_source.mem_nhds hp)) hr).snd
  let L (z : T) := (chartD B V (a t) (a z)).comp
    ((verticalSpace B V P.f (a z)).subtype.comp ((P.J (a z)).comp (p.vertLift (a z))))
  have hL (w : V) : ContinuousAt (fun z => L z w) t :=
    (P.smooth_J (fun y => p.vertLift y w) (a t) (p.smoothVert hp w)).continuousAt.comp ha
  have he (z : T) : ∑ i, b.repr (v z) i • L z (b i) = L z (v z) := by
    simpa only [map_sum, map_smul] using congrArg (L z) (b.sum_repr (v z))
  have hc : ContinuousAt (fun z => ∑ i, b.repr (v z) i • L z (b i)) t := by
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro i _
    exact (((b.coord i).continuous_of_finiteDimensional.continuousAt).comp hv).smul (hL _)
  apply (continuousAt_tangent_iff ha).mpr
  apply hc.congr_of_eventuallyEq
  filter_upwards [ha.preimage_mem_nhds (p.c.open_source.mem_nhds hp)] with z hz
  rw [he]
  simp only [L, LinearMap.comp_apply, v, vertical_coords p hz, Submodule.subtype_apply]

/-- Evaluate the original relative form along two continuous vertical fields.
The variables are allowed to move transversely to the fibers. -/
theorem continuousAt_relative (g : FiberwiseKahlerMetric P)
    {r q : (p : T) → verticalSpace B V P.f (a p)}
    (hr : ContinuousAt (fun p => (⟨a p, (r p).val⟩ : TX)) t)
    (hq : ContinuousAt (fun p => (⟨a p, (q p).val⟩ : TX)) t) :
    ContinuousAt (fun p => g.omegaRel.form (a p) (r p) (q p)) t := by
  have ha : ContinuousAt a t := ((FiberBundle.continuousAt_totalSpace _ _).mp hr).1
  let s := P.f (a t)
  obtain ⟨U,e,hU,he⟩ := P.locallyTrivial s
  let b := (e (a t)).2
  let c := e.trans ((chartAt B s).prod (chartAt V b))
  have hx : a t ∈ e.source := by rw [he.source_eq]; exact hU
  have h : a t ∈ c.source := by
    refine ⟨hx, ?_, mem_chart_source V b⟩
    change (e (a t)).1 ∈ (chartAt B s).source
    rw [he.over_base _ hx]
    exact mem_chart_source B s
  have hf : ContMDiffOn IX IX ∞ c c.source := he.forward_smooth s b
  let w (x : X) := (chartAt V b) (e x).2
  have hw : ContMDiffAt IX 𝓘(ℝ, V) ∞ w (a t) :=
    (ContinuousLinearMap.snd ℝ B V).contMDiff.contMDiffAt.comp _
      (hf.contMDiffAt (c.open_source.mem_nhds h))
  obtain ⟨A,hA⟩ := g.omegaRel.smooth U e he s b
  let d (x : X) := ((chartAt B s) (P.f x), w x)
  have hd : ContinuousAt d (a t) := by
    apply (c.continuousAt h).congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds h] with x hx'
    change ((chartAt B s) (P.f x), w x) = ((chartAt B s) (e x).1, w x)
    rw [he.over_base x hx'.1]
  have hA' : ContinuousAt A (d (a t)) :=
    (hA (a t) hU (mem_chart_source B s) (mem_chart_source V b)).1.continuousAt
  have H := (((hA'.comp hd).comp ha).clm_apply
    (continuousAt_velocity hw hr)).clm_apply (continuousAt_velocity hw hq)
  apply H.congr_of_eventuallyEq
  filter_upwards [ha.preimage_mem_nhds (c.open_source.mem_nhds h)] with z hz
  have hs : P.f (a z) ∈ U := by rw [← Set.mem_preimage, ← he.source_eq]; exact hz.1
  have hs' : P.f (a z) ∈ (chartAt B s).source := by rw [← he.over_base _ hz.1]; exact hz.2.1
  exact (hA (a z) hs hs' hz.2.2).2 _ _

/-- The canonical two-form in (3.2) is continuous on the Whitney sum. -/
theorem continuous_connectionForm (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f) :
    ContinuousForm (connectionForm g H) := by
  let diag := (FiberBundle.Prod.isInducing_diag (B × V) (TangentSpace IX : X → Type u)
    (B × V) (TangentSpace IX : X → Type u)).continuous
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact continuousAt_relative g (a := fun p : Pair => p.1)
    (r := fun p => verticalProjection H p.1 p.2.1)
    (q := fun p => verticalProjection H p.1 p.2.2)
    (H.smooth.continuous.comp diag.fst).continuousAt
    (H.smooth.continuous.comp diag.snd).continuousAt

variable [IsManifold 𝓘(ℝ, B) ∞ S]
  (u : SmoothSection B V P.f) (H : RealConnection B V P.f)

local notation "TS" => TangentBundle 𝓘(ℝ, B) S

/-- Applying the horizontal lift along a section is continuous because it
is the difference of the tangent map and its vertical projection. -/
theorem continuousAt_lift {s : S} {b : S → B}
    (hb : ContinuousAt (fun y => (⟨y,b y⟩ : TS)) s) :
    ContinuousAt (fun y => (⟨u.map y, H.lift (u.map y) (b y)⟩ : TX)) s := by
  have h₁ : ContinuousAt (fun y => (⟨u.map y, du u y (b y)⟩ : TX)) s :=
    (u.smooth.continuous_tangentMap (by simp)).continuousAt.comp hb
  have h₂ : ContinuousAt (fun y => (⟨u.map y,(realDerivative u H y (b y)).val⟩ : TX)) s :=
    (smooth_realDerivative u H).continuous.continuousAt.comp hb
  rw [continuousAt_tangent_iff u.smooth.continuous.continuousAt] at h₁ h₂ ⊢
  have h := h₁.sub h₂
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun y => by simp only [Pi.sub_apply, realDerivative_apply, map_sub,
    sub_sub_cancel]

/-- Pullback of the real vertical metric by the covariant derivative. -/
def verticalEnergyForm (g : FiberwiseKahlerMetric P) (s : S) : B →ₗ[ℝ] B →ₗ[ℝ] ℝ :=
  (g.omegaRel.form (u.map s)).compl₁₂ (realDerivative u H s)
    ((P.J (u.map s)).comp (realDerivative u H s))

theorem continuousAt_verticalEnergyForm (g : FiberwiseKahlerMetric P)
    {s : S} {b c : S → B}
    (hb : ContinuousAt (fun y => (⟨y,b y⟩ : TS)) s)
    (hc : ContinuousAt (fun y => (⟨y,c y⟩ : TS)) s) :
    ContinuousAt (fun y => verticalEnergyForm u H g y (b y) (c y)) s := by
  exact continuousAt_relative g (a := u.map)
    (r := fun y => realDerivative u H y (b y))
    (q := fun y => P.J (u.map y) (realDerivative u H y (c y)))
    ((smooth_realDerivative u H).continuous.continuousAt.comp hb)
    (continuousAt_verticalJ P (r := fun y => realDerivative u H y (c y))
      ((smooth_realDerivative u H).continuous.continuousAt.comp hc))

end NonlinearBKNMorphism.Bochner
