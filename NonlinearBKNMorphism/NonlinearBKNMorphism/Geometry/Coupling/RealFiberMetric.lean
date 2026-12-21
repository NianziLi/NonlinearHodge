import NonlinearBKNMorphism.Geometry.HarmonicMetric.ConnectionTwo
import NonlinearBKNMorphism.Geometry.Coupling.BundleRelative
import NonlinearBKNMorphism.Analysis.Bochner.MetricVolume

/-!
# A real model for the Kähler metric on a fiber

A smooth trivialization identifies the typical real manifold with a fiber.
Its differential transports the relative complex structure and metric.
No complex chart on the typical fiber is required.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Coupling.Global.RealFiber

open Bochner Graphs.Hamiltonian
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

local instance realFiberMetricSmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IY" => 𝓘(ℝ,V)

/-- The fiber parametrization obtained by fixing the first component. -/
def incl (e : OpenPartialHomeomorph X (S × Y)) (s : S) (y : Y) : X :=
  e.symm (s, y)

variable (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)
    {U : Set S} {e : OpenPartialHomeomorph X (S × Y)}
    (tr : SmoothTrivialization (B := B) (V := V) P.f U e)
    {s : S} (hs : s ∈ U)

include tr hs

theorem in_target (y : Y) : (s,y) ∈ e.target := by
  rw [tr.target_eq]
  exact ⟨hs, mem_univ y⟩

theorem over_base (y : Y) : P.f (incl e s y) = s := by
  have h := in_target P tr hs y
  exact (tr.over_base _ (e.map_target h)).symm.trans (congrArg Prod.fst (e.right_inv h))

/-- Identification with the actual level set, with the original inclusion as value. -/
def equiv : Y ≃ {x : X // P.f x = s} where
  toFun y := ⟨incl e s y, over_base P tr hs y⟩
  invFun x := (e x.val).2
  left_inv y := congrArg Prod.snd (e.right_inv (in_target P tr hs y))
  right_inv x := by
    have hx : x.val ∈ e.source := by rw [tr.source_eq, mem_preimage, x.property]; exact hs
    have he : (s, (e x.val).2) = e x.val := Prod.ext ((tr.over_base _ hx).trans x.property).symm rfl
    exact Subtype.ext ((congrArg e.symm he).trans (e.left_inv hx))

@[simp] theorem equiv_apply (y : Y) : (equiv P tr hs y).val = incl e s y := rfl

theorem smooth : ContMDiff IY IX ∞ (incl e s) := by
  intro y
  let q : RelativeChart P := ⟨U, e, tr, s, y⟩
  let c := chartAt B s
  let a := chartAt V y
  let p := fun z : Y => (c s, a z)
  have ha : y ∈ a.source := mem_chart_source V y
  have hc : s ∈ c.source := mem_chart_source B s
  have ht : p y ∈ q.c.target := by
    refine ⟨⟨c.map_source hc, a.map_source ha⟩, ?_⟩
    change (c.symm (c s), a.symm (a y)) ∈ e.target
    rw [c.left_inv hc, a.left_inv ha]
    exact in_target P tr hs y
  have h₁ : ContMDiffOn IY IY ∞ a a.source := contMDiffOn_chart
  have hp : ContMDiffAt IY IX ∞ p y :=
    contMDiffAt_const.prodMk_space (h₁.contMDiffAt (a.open_source.mem_nhds ha))
  apply ((q.inverse.contMDiffAt (q.c.open_target.mem_nhds ht)).comp y hp).congr_of_eventuallyEq
  filter_upwards [a.open_source.mem_nhds ha] with z hz
  change e.symm (s,z) = e.symm (c.symm (c s), a.symm (a z))
  rw [c.left_inv hc, a.left_inv hz]

theorem inj (y : Y) : Function.Injective (D V (B × V) (incl e s) y) := by
  let r := fun x : X => (e x).2
  have he : r ∘ incl e s = id :=
    funext fun z => congrArg Prod.snd (e.right_inv (in_target P tr hs z))
  have hx : incl e s y ∈ e.source := e.map_target (in_target P tr hs y)
  have hr : MDifferentiableAt IX IY r (incl e s y) :=
    ((RelativeCover.smooth_second tr).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hd := mfderiv_comp y hr (((smooth P tr hs) y).mdifferentiableAt (by simp))
  rw [he, mfderiv_id] at hd
  have hl : Function.LeftInverse (D (B × V) V r (incl e s y)) (D V (B × V) (incl e s) y) :=
    fun v => DFunLike.congr_fun hd.symm v
  exact hl.injective

theorem vertical_mem (y : Y) (v : V) :
    D V (B × V) (incl e s) y v ∈ verticalSpace B V P.f (incl e s y) := by
  have he : P.f ∘ incl e s = fun _ => s := funext (over_base P tr hs)
  have hd := mfderiv_comp y ((P.smooth _).mdifferentiableAt (by simp))
    (((smooth P tr hs) y).mdifferentiableAt (by simp))
  rw [he, mfderiv_const] at hd
  exact DFunLike.congr_fun hd.symm v

/-- The differential of the fiber inclusion identifies the model with the entire
vertical tangent space. -/
def vertical (y : Y) : V ≃ₗ[ℝ] verticalSpace B V P.f (incl e s y) := by
  let L := (D V (B × V) (incl e s) y).toLinearMap.codRestrict
    (verticalSpace B V P.f (incl e s y)) (vertical_mem P tr hs y)
  have hi : Function.Injective L := fun _ _ h => inj P tr hs y (congrArg Subtype.val h)
  refine LinearEquiv.ofBijective L ⟨hi, ?_⟩
  obtain ⟨q, hq⟩ := ProductPatch.existsAt P (incl e s y)
  let E := LinearEquiv.ofBijective (q.vertLift _) (q.vertLift_bijective hq)
  let : FiniteDimensional ℝ (verticalSpace B V P.f (incl e s y)) :=
    Module.Finite.of_surjective E.toLinearMap E.surjective
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank E.finrank_eq).mp hi

@[simp] theorem vertical_val (y : Y) (v : V) :
    (vertical P tr hs y v).val = D V (B × V) (incl e s) y v := rfl

/-- Transport the vertical complex structure to the real typical fiber. -/
def J (y : Y) : V →ₗ[ℝ] V :=
  let L := vertical P tr hs y
  L.symm.toLinearMap.comp ((P.J (incl e s y)).comp L.toLinearMap)

theorem vertical_J (y : Y) (v : V) :
    vertical P tr hs y (J P tr hs y v) =
      P.J (incl e s y) (vertical P tr hs y v) :=
  (vertical P tr hs y).apply_symm_apply _

theorem J_sq (y : Y) (v : V) : J P tr hs y (J P tr hs y v) = -v := by
  apply (vertical P tr hs y).injective
  rw [vertical_J, vertical_J, P.square, map_neg]

private theorem continuous_vertical {y : Y} {p : Y → V}
    (hp : ContinuousAt (fun z => (⟨z,p z⟩ : TangentBundle IY Y)) y) :
    ContinuousAt (fun z =>
      (⟨incl e s z,(vertical P tr hs z (p z)).val⟩ : TangentBundle IX X)) y :=
  ((smooth P tr hs).continuous_tangentMap (by simp)).continuousAt.comp hp

variable {P}

omit tr hs in
private theorem relative_symm (x : X) (v w : verticalSpace B V P.f x) :
    g.omegaRel.form x v (P.J x w) = g.omegaRel.form x w (P.J x v) := by
  have ha : (g.omegaRel.form x).IsAlt := g.omegaRel.alternating x
  have h := g.omegaRel.invariant x v (P.J x w)
  rw [P.square, map_neg] at h
  exact h.symm.trans (ha.neg _ _)

/-- The pullback of the fiberwise Riemannian metric along the chosen inclusion. -/
def metric : MetricTensor V Y where
  form y :=
    let L := vertical P tr hs y
    (g.omegaRel.form (incl e s y)).compl₁₂ L.toLinearMap
      ((P.J (incl e s y)).comp L.toLinearMap)
  symm y v w := relative_symm g _ (vertical P tr hs y v) (vertical P tr hs y w)
  pos y v hv := (g.kahler s ⟨incl e s y, over_base P tr hs y⟩).1 _
    ((vertical P tr hs y).map_ne_zero_iff.mpr hv)
  regular y p q hp hq := by
    let r := fun z => vertical P tr hs z (p z)
    let t := fun z => vertical P tr hs z (q z)
    exact continuousAt_relative g (a := incl e s) (r := r)
      (q := fun z => P.J (incl e s z) (t z))
      (continuous_vertical P tr hs hp)
      (continuousAt_verticalJ P (a := incl e s) (r := t) (continuous_vertical P tr hs hq))

/-- Compatibility with the restriction of the canonical connection two-form. -/
theorem metric_J (y : Y) (v w : V) :
    (metric g tr hs).form y (J P tr hs y v) w =
      val (Subfibrations.pullTwo V (incl e s) (connectionTwo g H)) y ![v,w] := by
  rw [val_pull]
  change g.omegaRel.form (incl e s y) (vertical P tr hs y (J P tr hs y v))
    (P.J (incl e s y) (vertical P tr hs y w)) = _
  rw [vertical_J, g.omegaRel.invariant]
  exact ((connectionTwo_induces g H).restricts _ (vertical P tr hs y v)
    (vertical P tr hs y w)).symm

end NonlinearBKNMorphism.Coupling.Global.RealFiber
