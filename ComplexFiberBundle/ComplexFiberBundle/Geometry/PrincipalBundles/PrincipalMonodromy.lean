import ComplexFiberBundle.Geometry.FlatBundles.FlatHolomorphicReconstruction

/-! # Monodromy of a flat right_eq atlas -/

noncomputable section
open CategoryTheory Set Filter Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts

open Suspension

section FiberMaps

variable {ι B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
  (Z : FiberBundleCore ι B F)

/-- Apply a single map to the fiber label in the reference bundle coordinates. -/
def mapAlongFibers (R : F → F) (z : Z.TotalSpace) : Z.TotalSpace :=
  ⟨z.1,R z.2⟩

/-- If a fiber map commutes with the transition maps, continuity in
the model fiber implies continuity on the actual bundle. -/
theorem continuous_mapAlongFibers (R : F → F) (hR : Continuous R)
    (equivariant : ∀ i j b, b ∈ Z.baseSet i ∩ Z.baseSet j →
       ∀ y, Z.coordChange i j b (R y) = R (Z.coordChange i j b y)) :
    Continuous (mapAlongFibers Z R) := by
  rw [continuous_iff_continuousAt]
  intro z
  let i := Z.indexAt z.1
  let e := (Z.localTriv i).toOpenPartialHomeomorph
  let m : B × F → B × F := fun q => (q.1,R q.2)
  have hm : Continuous m := continuous_fst.prodMk (hR.comp continuous_snd)
  have hz : z ∈ e.source := (Z.localTriv i).mem_source.mpr (Z.mem_baseSet_at _)
  have hTarget (q : Z.TotalSpace) (hq : q ∈ e.source) : m (e q) ∈ e.target := by
    change m (e q) ∈ (Z.localTriv i).target
    rw [(Z.localTriv i).target_eq]
    exact ⟨(Z.localTriv i).mem_source.mp hq,mem_univ _⟩
  have germ : mapAlongFibers Z R =ᶠ[𝓝 z] e.symm ∘ m ∘ e := by
    filter_upwards [e.open_source.mem_nhds hz] with q hq
    have mem : q.1 ∈ Z.baseSet i := (Z.localTriv i).mem_source.mp hq
    have hs : mapAlongFibers Z R q ∈ e.source := (Z.localTriv i).mem_source.mpr mem
    have eq : e (mapAlongFibers Z R q) = m (e q) := by
      apply Prod.ext
      · rfl
      · exact equivariant (Z.indexAt q.1) i q.1 ⟨Z.mem_baseSet_at _,mem⟩ q.2
    have h := congrArg e.symm eq
    rw [e.left_inv hs] at h
    exact h
  have hMe : ContinuousAt (m ∘ e) z := (hm.continuousAt : ContinuousAt m (e z)).comp (e.continuousAt hz)
  have h : ContinuousAt (e.symm ∘ m ∘ e) z := (e.symm.continuousAt (hTarget z hz)).comp (f := m ∘ e) hMe
  exact h.congr_of_eventuallyEq germ

end FiberMaps

universe u
variable {ι B : Type u} [TopologicalSpace B] (Y : ComplexManifold.{u}) [Group Y.carrier]
  (Z : FiberBundleCore ι B Y.carrier)

/-- The flat product charts are principal charts when the transitions
commute with all right multiplications in the structure group. -/
def RightEquivariant : Prop :=
  ∀ i j s, s ∈ Z.baseSet i ∩ Z.baseSet j → ∀ y g : Y.carrier,
    Z.coordChange i j s (y*g) = Z.coordChange i j s y * g

variable (flat : Flat Z) (right_eq : RightEquivariant Y Z)
include right_eq

local notation "P" => horizontalCore Z flat
local notation "cov" => horizontal_isCoveringMap Z flat

private def plaqueRight (g : Y.carrier) : Plaque Y.carrier → Plaque Y.carrier :=
  fun y => ⟨y.point * g⟩

/-- Right multiplication acts continuously on the horizontal covering
and lies over the identity of the base. -/
theorem continuous_horizontalRight (g : Y.carrier) :
    Continuous (mapAlongFibers P (plaqueRight Y g)) := by
  apply continuous_mapAlongFibers _ _ continuous_of_discreteTopology
  intro i j s hs y
  exact congrArg Plaque.mk (right_eq i j s hs y.point g)

/-- Unique continuation on the actual horizontal covering commutes with
the principal right action. -/
theorem continuedValue_right {s t : B} (γ : Path s t) (v : unitInterval)
    (y g : Y.carrier) :
    continuedValue Y Z flat γ v (y*g) = continuedValue Y Z flat γ v y * g := by
  let R := mapAlongFibers P (plaqueRight Y g)
  let lift := continued Y Z flat γ y
  have eq : R ∘ lift = continued Y Z flat γ (y*g) := by
    apply ((cov).eq_liftPath_iff (γ := γ.toContinuousMap)
      (e := (⟨s,Plaque.mk (y*g)⟩ : (P).TotalSpace)) γ.source).2
    refine ⟨(continuous_horizontalRight Y Z flat right_eq g).comp lift.continuous, ?_, ?_⟩
    · funext t
      exact continued_base Y Z flat γ y t
    · change R (lift 0) = R ⟨s,Plaque.mk y⟩
      exact congrArg R ((cov).liftPath_zero γ.toContinuousMap ⟨s,Plaque.mk y⟩ γ.source)
  exact (congrArg (fun k : (P).TotalSpace => k.2.point) (congrFun eq v)).symm

variable (hol : FiberHolomorphic Y Z)

/-- In actual fiber coordinates every holomorphic transport acts by
left multiplication by its value on the group identity. -/
theorem principalTransport_left_mul {s t : FundamentalGroupoid B} (a : s ⟶ t)
    (y : Y.carrier) :
    ((atlasTransport Y Z flat hol).map a).toFun y =
      (show Y.carrier from ((atlasTransport Y Z flat hol).map a).toFun (1 : Y.carrier)) * y := by
  induction a using Quotient.inductionOn with
  | h γ =>
    change continuedValue Y Z flat γ 1 y =
      continuedValue Y Z flat γ 1 1 * y
    simpa only [one_mul] using continuedValue_right Y Z flat right_eq γ 1 1 y

/-- The transport of a flat right_eq atlas takes values in the
structure group, acting by left multiplication in each fiber. -/
def principalTransport : FundamentalGroupoid B ⥤ SingleObj Y.carrier where
  obj _ := SingleObj.star _
  map a := ((atlasTransport Y Z flat hol).map a).toFun (1 : Y.carrier)
  map_id s := by
    exact congrArg (fun F : (atlasTransport Y Z flat hol).obj s ⟶ (atlasTransport Y Z flat hol).obj s =>
      (show Y.carrier from F.toFun (1 : Y.carrier))) ((atlasTransport Y Z flat hol).map_id s)
  map_comp a b := by
    change ((atlasTransport Y Z flat hol).map (a ≫ b)).toFun (1 : Y.carrier) =
      (show Y.carrier from ((atlasTransport Y Z flat hol).map b).toFun (1 : Y.carrier)) *
      (show Y.carrier from ((atlasTransport Y Z flat hol).map a).toFun (1 : Y.carrier))
    rw [Functor.map_comp]
    exact principalTransport_left_mul Y Z flat right_eq hol b _

/-- Restricting the actual principal transport to loops gives a
representation of the fundamental group into the structure group. -/
def principalMonodromy (s : B) : FundamentalGroup B s →* Y.carrier where
  toFun a := (principalTransport Y Z flat right_eq hol).map a.asHom
  map_one' := (principalTransport Y Z flat right_eq hol).map_id (.mk s)
  map_mul' a b := (principalTransport Y Z flat right_eq hol).map_comp b.asHom a.asHom

end NonlinearHodge.PaperGeometry.FlatCharts
