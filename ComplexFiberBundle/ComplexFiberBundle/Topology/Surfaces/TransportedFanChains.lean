import ComplexFiberBundle.Topology.Surfaces.OrientedMarkedPolygon
import ComplexFiberBundle.Topology.Surfaces.FanPunctureTransfer
import ComplexFiberBundle.Topology.Surfaces.FanSectorBoundary

noncomputable section
open Set Metric Filter
open NzLean.HolomorphicConnections
open NzLean.HolomorphicConnections.PolygonFace
open ComplexFiberBundle.Topology.Surfaces.CommutatorPolygon
open scoped Manifold Topology unitInterval
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {S : Type*} [TopologicalSpace S] {g : ℕ} (F : Space g .polygon ≃ₜ S)

/-- Each basis element is an actual characteristic map into S. Parameter
s traverses the outer edge in the positive cyclic direction, and r is the
radius. The edge r=0 contracts to the center. The orientation is (r,s). -/
def tileMap (i : Side g) : I × I → S := F ∘ fanTriangle i

lemma tileMap_continuous (i : Side g) : Continuous (tileMap F i) :=
  F.continuous.comp (fanTriangle_cont i)

lemma tileMap_injective : Function.Injective (tileMap F) := by
  intro i j he
  exact fanTriangle_inj g (funext fun p => F.injective (congrFun he p))

abbrev FaceBasis := ↥(Set.range (tileMap F))

def faceIndex : Side g ≃ FaceBasis F := Equiv.ofInjective _ (tileMap_injective F)

lemma faceIndex_apply (i : Side g) (u : I × I) :
    (faceIndex F i).val u = F (fanTriangle i u) := rfl

lemma everyFace (z : S) : ∃ c : FaceBasis F, z ∈ range c.val := by
  obtain ⟨y,rfl⟩ := F.surjective z
  obtain ⟨x,rfl⟩ := chart_surjective g .polygon y
  obtain ⟨⟨i,s,r⟩,rfl⟩ := diskSector_surjective g x
  exact ⟨faceIndex F i,(s,r),rfl⟩

lemma face_contains (p : Inside g) (i : Side g) :
    F (.face p) ∈ range (faceIndex F i).val ↔ triangle i p.val.val := by
  rw [sector_iff]
  constructor
  · rintro ⟨⟨s,r⟩,h⟩
    exact ⟨s,r,(chart_eq_face .polygon _ p).mp (F.injective h)⟩
  · rintro ⟨s,r,h⟩
    exact ⟨(s,r),congrArg F ((chart_eq_face .polygon _ p).mpr h)⟩

def survives (A : Cut g) (c : FaceBasis F) : Prop :=
  ∃ u, c.val u ∉ removed F A

theorem survives_iff (A : Cut g) (i : Side g) :
    survives F A (faceIndex F i) ↔ liveCell .polygon A (triangle i) := by
  constructor
  · rintro ⟨⟨s,r⟩,h⟩
    refine ⟨diskSector (i,s,r),(sector_iff _ _).mpr ⟨s,r,rfl⟩,?_⟩
    exact fun e => h ((removed_iff F A _).mpr e)
  rintro ⟨x,hx,ht⟩
  obtain ⟨s,r,rfl⟩ := (sector_iff _ _).mp hx
  exact ⟨(s,r),fun e => ht ((removed_iff F A _).mp e)⟩

/-- The relative one-cells retain their incidence labels and the actual
oriented parametrizations. In particular the two ends of a loop may agree. -/
def pathOf {A : Cut g} : OneCell g .polygon A → I → Space g .polygon
  | .radial i _ => fanSpoke i
  | .outer e _ => fanRim e

structure EdgeBasis (A : Cut g) where
  label : OneCell g .polygon A
  path : I → S
  formula : path = F ∘ pathOf label

def edgeIndex (A : Cut g) : OneCell g .polygon A ≃ EdgeBasis F A where
  toFun i := ⟨i,_,rfl⟩
  invFun e := e.label
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i,p,rfl⟩
    rfl

lemma edgeIndex_apply {A : Cut g} (i : OneCell g .polygon A) (t : I) :
    (edgeIndex F A i).path t = F (pathOf i t) := rfl

lemma edge_continuous {A : Cut g} (i : EdgeBasis F A) : Continuous i.path := by
  rw [i.formula]
  apply F.continuous.comp
  cases i.label with
  | radial k _ => exact fanSpoke_cont k
  | outer e _ => exact fanRim_cont e

def carry {α β : Type*} (e : α ≃ β) : (α → ℤ) ≃+ (β → ℤ) where
  toFun c := c ∘ e.symm
  invFun c := c ∘ e
  left_inv c := funext fun i => congrArg c (e.symm_apply_apply i)
  right_inv c := funext fun i => congrArg c (e.apply_symm_apply i)
  map_add' _ _ := rfl

lemma carry_apply {α β : Type*} (e : α ≃ β) (c : α → ℤ) (i : α) :
    carry e c (e i) = c i := congrArg c (e.symm_apply_apply i)

def pushTwo := carry (faceIndex F)
def pushOne (A : Cut g) := carry (edgeIndex F A)

lemma pushTwo_coeff (c : Side g → ℤ) (i : Side g) :
    pushTwo F c (faceIndex F i) = c i := carry_apply _ _ _

lemma pushOne_coeff (A : Cut g) (c : OneCell g .polygon A → ℤ) (i : OneCell g .polygon A) :
    pushOne F A c (edgeIndex F A i) = c i := carry_apply _ _ _

/-- The outgoing radial contribution is positive, the incoming one
negative. The rim collects the oriented occurrences of each generator. -/
def edgeCoefficient {A : Cut g} (c : FaceBasis F → ℤ)
    (j : EdgeBasis F A) : ℤ :=
  match j.label with
  | .radial i _ => c (faceIndex F i) - c (faceIndex F (prevSide i))
  | .outer e _ => rimBoundary .polygon (fun i => c (faceIndex F i)) e

def differential (A : Cut g) :
    (FaceBasis F → ℤ) →+ (EdgeBasis F A → ℤ) :=
  (pushOne F A).toAddMonoidHom.comp ((cellularBoundary g .polygon A).comp
    (pushTwo F).symm.toAddMonoidHom)

lemma differential_coeff (A : Cut g) (c : FaceBasis F → ℤ) (j : EdgeBasis F A) :
    differential F A c j = edgeCoefficient F c j := by
  change boundaryCoeff .polygon A (fun i => c (faceIndex F i)) j.label = _
  unfold edgeCoefficient
  cases j.label <;> rfl

theorem boundary_natural (A : Cut g) (c : Side g → ℤ) :
    differential F A (pushTwo F c) = pushOne F A (cellularBoundary g .polygon A c) := by
  change pushOne F A (cellularBoundary _ _ _ ((pushTwo F).symm (pushTwo F c))) = _
  rw [AddEquiv.symm_apply_apply]

def cycles (A : Cut g) : AddSubgroup (FaceBasis F → ℤ) where
  carrier := {c | (∀ i, ¬survives F A i → c i = 0) ∧ differential F A c = 0}
  zero_mem' := ⟨fun _ _ => rfl,map_zero _⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i hi => ?_,?_⟩
    · change a i + b i = 0
      rw [ha.1 i hi,hb.1 i hi,add_zero]
    · rw [map_add,ha.2,hb.2,add_zero]
  neg_mem' := by
    intro a ha
    refine ⟨fun i hi => ?_,?_⟩
    · change -a i = 0
      rw [ha.1 i hi,neg_zero]
    · rw [map_neg,ha.2,neg_zero]

/-- Integral H₂ of the indicated finite two-dimensional cellular pair
on S. There are no degree-three cells. -/
abbrev CellularH2 (A : Cut g) := ↥(cycles F A)

theorem pushTwo_cycle (A : Cut g) (c : Side g → ℤ) :
    pushTwo F c ∈ cycles F A ↔ c ∈ topCycles g .polygon A := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_,?_⟩
    · rw [← pushTwo_coeff F c i]
      exact h.1 _ ((survives_iff F A i).not.mpr hi)
    · apply (pushOne F A).injective
      rw [← boundary_natural,h.2,map_zero]
  · intro h
    refine ⟨fun i hi => ?_,?_⟩
    · obtain ⟨i,rfl⟩ := (faceIndex F).surjective i
      rw [pushTwo_coeff]
      exact h.1 _ ((survives_iff F A i).not.mp hi)
    · rw [boundary_natural,h.2,map_zero]

def pushH2 (A : Cut g) : H2 g .polygon A ≃+ CellularH2 F A where
  toFun c := ⟨pushTwo F c.val,(pushTwo_cycle F A _).mpr c.property⟩
  invFun c := ⟨(pushTwo F).symm c.val,(pushTwo_cycle F A _).mp
    (by rw [AddEquiv.apply_symm_apply]; exact c.property)⟩
  left_inv c := Subtype.ext ((pushTwo F).symm_apply_apply c.val)
  right_inv c := Subtype.ext ((pushTwo F).apply_symm_apply c.val)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma pushH2_coeff {A : Cut g} (z : H2 g .polygon A) (i : Side g) :
    (pushH2 F A z).val (faceIndex F i) = z.val i := pushTwo_coeff _ _ _

/-- The characteristic maps on S attach along the actual transported
edge paths. The two radial sides have opposite induced orientations. -/
theorem attachment (i : Side g) (s r : I) :
    tileMap F i (s,0) = F (PolygonFace.chart .polygon (centre g)) ∧
    tileMap F i (0,r) = F (fanSpoke i r) ∧
    tileMap F i (1,r) = F (fanSpoke (nextSide i) r) ∧
    (letter i .polygon = none → tileMap F i (s,1) = F (.rim (vertex g))) ∧
    ∀ e b, letter i .polygon = some (e,b) →
      tileMap F i (s,1) = F (fanRim e (if b then σ s else s)) :=
  ⟨congrArg F (fanTriangle_bottom i s),congrArg F (fanTriangle_left i r),
    congrArg F (fanTriangle_right i r),fun h => congrArg F (fanTriangle_null h s),
    fun _ _ h => congrArg F (fanTriangle_top h s)⟩

theorem face_cover : (⋃ c : FaceBasis F, range c.val) = univ :=
  eq_univ_of_forall fun z => mem_iUnion.mpr (everyFace F z)

theorem image_topology : Topology.IsQuotientMap
    (fun z : Side g × I × I => tileMap F z.1 z.2) := by
  have h : Continuous (fun z : Side g × I × I => tileMap F z.1 z.2) :=
    continuous_prod_of_discrete_left.mpr (tileMap_continuous F)
  have hs : Function.Surjective (fun z : Side g × I × I => tileMap F z.1 z.2) := by
    intro z
    obtain ⟨y,rfl⟩ := F.surjective z
    obtain ⟨x,rfl⟩ := chart_surjective g .polygon y
    obtain ⟨w,rfl⟩ := diskSector_surjective g x
    exact ⟨w,rfl⟩
  have : T2Space (Space g .polygon) := (polygonTopology _).2.1
  have : T2Space S := F.t2Space
  exact Topology.IsQuotientMap.of_surjective_continuous hs h

end ComplexFiberBundle.Topology.Surfaces.DiskCuts.ImageFan
end
