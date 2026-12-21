import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyDevelopment
import NonlinearBKNMorphism.Geometry.Correspondence.PathComparison

/-!
# Varying fiber coordinates on an open sheet

The topology on the suspension is the quotient topology. An arbitrary
local section of the path cover, followed by a continuous change of fiber
coordinates with continuous inverse, gives a product chart in that topology.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000

variable {K : KahlerBase.{0}} {L : ReductiveOfKahlerType K}

local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "D" => atlas K

structure GaugePatch (L : ReductiveOfKahlerType K) (s : S) where
  domain : Set B
  isOpen : IsOpen domain
  center : chartAt B s s ∈ domain
  target : domain ⊆ (chartAt B s).target
  path : B → PathCover K
  lift : ∀ z ∈ domain, endpoint (path z) = (chartAt B s).symm z
  regular : ContinuousOn path domain
  gauge : B → (L.Y.carrier ≃ L.Y.carrier)
  forward : ∀ t : B × L.Y.carrier, t.1 ∈ domain →
    ContinuousAt (fun w : B × L.Y.carrier => gauge w.1 w.2) t
  backward : ∀ t : B × L.Y.carrier, t.1 ∈ domain →
    ContinuousAt (fun w : B × L.Y.carrier => (gauge w.1).symm w.2) t

namespace GaugePatch

variable {s : K.S.carrier} (a : GaugePatch L s)

def baseDomain : Set S := (chartAt B s).source ∩ chartAt B s ⁻¹' a.domain

theorem baseOpen : IsOpen a.baseDomain := (chartAt B s).isOpen_inter_preimage a.isOpen

theorem baseCenter : s ∈ a.baseDomain := ⟨mem_chart_source _ _,a.center⟩

def raw (x : X) : Y := (D).read L (a.path (chartAt B s ((D).project L x))) x

def fiber (x : X) : Y :=
  (a.gauge (chartAt B s ((D).project L x))).symm (a.raw x)

def place (z : B) (y : Y) : X := (D).point L (a.path z) (a.gauge z y)

theorem proj_place {z : B} (hz : z ∈ a.domain) (y : Y) :
    (D).project L (a.place z y) = (chartAt B s).symm z := a.lift z hz

theorem base_place {z : B} (hz : z ∈ a.domain) (y : Y) :
    chartAt B s ((D).project L (a.place z y)) = z := by
  rw [a.proj_place hz,(chartAt B s).right_inv (a.target hz)]

theorem fiber_place {z : B} (hz : z ∈ a.domain) (y : Y) :
    a.fiber (a.place z y) = y := by
  rw [fiber,raw,a.base_place hz,place,CoverAtlas.read_point,Equiv.symm_apply_apply]

theorem place_fiber {x : X} (h : (D).project L x ∈ a.baseDomain) :
    a.place (chartAt B s ((D).project L x)) (a.fiber x) = x := by
  rw [place,fiber,Equiv.apply_symm_apply,raw]
  apply CoverAtlas.read_inverse
  exact ((a.lift _ h.2).trans ((chartAt B s).left_inv h.1)).symm

theorem raw_continuous {x : X} (h : (D).project L x ∈ a.baseDomain) :
    ContinuousAt a.raw x := by
  let e := chartAt B s
  let q (t : X) := a.path (e ((D).project L t))
  have hc : ContinuousAt q x :=
    (a.regular.continuousAt (a.isOpen.mem_nhds h.2)).comp (f := fun t => e ((D).project L t))
      ((e.continuousAt h.1).comp ((D).continuous_project L).continuousAt)
  have hx : (D).π (q x) = (D).project L x := (a.lift _ h.2).trans (e.left_inv h.1)
  have hm : x ∈ ((D).chart L (q x)).source :=
    ((D).chart_source _ _ _).mpr (hx ▸ (D).sheet_center (q x))
  refine ((((D).chart L (q x)).continuousAt hm).snd).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually ((D).left (q x)),
    ((D).continuous_project L).continuousAt.eventually (a.baseOpen.eventually_mem h)] with t ht ht'
  change (D).read L (q t) t = (D).read L ((D).branch (q x) ((D).project L t)) t
  have he : (D).π (q t) = (D).project L t := (a.lift _ ht'.2).trans (e.left_inv ht'.1)
  rw [← he,show (D).branch (q x) ((D).π (q t)) = q t from ht]

def product : OpenPartialHomeomorph X (B × Y) where
  source := (D).project L ⁻¹' a.baseDomain
  target := a.domain ×ˢ univ
  toFun x := (chartAt B s ((D).project L x),a.fiber x)
  invFun t := a.place t.1 t.2
  map_source' _ h := ⟨h.2,mem_univ _⟩
  map_target' t h := by
    change (D).project L (a.place t.1 t.2) ∈ a.baseDomain
    rw [a.proj_place h.1]
    exact ⟨(chartAt B s).map_target (a.target h.1),by
      change chartAt B s ((chartAt B s).symm t.1) ∈ a.domain
      rw [(chartAt B s).right_inv (a.target h.1)]
      exact h.1⟩
  left_inv' _ h := a.place_fiber h
  right_inv' t h := Prod.ext (a.base_place h.1 t.2) (a.fiber_place h.1 t.2)
  open_source := a.baseOpen.preimage ((D).continuous_project L)
  open_target := a.isOpen.prod isOpen_univ
  continuousOn_toFun := by
    intro x hx
    have h : (D).project L x ∈ a.baseDomain := hx
    have hc : ContinuousAt (fun t => chartAt B s ((D).project L t)) x :=
      ((chartAt B s).continuousAt h.1).comp ((D).continuous_project L).continuousAt
    exact (hc.prodMk ((a.backward (_,a.raw x) h.2).comp
      (f := fun t => (chartAt B s ((D).project L t),a.raw t)) (hc.prodMk (a.raw_continuous h)))).continuousWithinAt
  continuousOn_invFun := by
    intro w hw
    have hc : ContinuousAt (fun t : B × Y => a.path t.1) w :=
      (a.regular.continuousAt (a.isOpen.mem_nhds hw.1)).comp continuousAt_fst
    exact (((D).point_continuous L).continuousAt.comp
      (hc.prodMk (a.forward w hw.1))).continuousWithinAt

def coord (y : Y) : OpenPartialHomeomorph X (B × V) :=
  a.product.trans ((OpenPartialHomeomorph.refl B).prod (chartAt V y))

theorem source (y : Y) (x : X) :
    x ∈ (a.coord y).source ↔ (D).project L x ∈ a.baseDomain ∧
      a.fiber x ∈ (chartAt V y).source :=
  ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,mem_univ _,h.2⟩⟩

theorem range (y : Y) (z : B × V) :
    z ∈ (a.coord y).target ↔ z.1 ∈ a.domain ∧ z.2 ∈ (chartAt V y).target :=
  ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h => ⟨⟨mem_univ _,h.2⟩,h.1,mem_univ _⟩⟩

theorem coord_apply (y : Y) (x : X) :
    a.coord y x = (chartAt B s ((D).project L x),chartAt V y (a.fiber x)) := rfl

theorem inv_apply (y : Y) (z : B × V) :
    (a.coord y).symm z = a.place z.1 ((chartAt V y).symm z.2) := rfl

end GaugePatch

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
