import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedTotalImages
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  [ChartedSpace W B] [ChartedSpace V T] [IsManifold 𝓘(ℝ,W) ∞ B]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} {f : Fiber p x ≃ₜ Fiber q y}

variable {K L : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [ChartedSpace K Y] [ChartedSpace L Z]

/-- The total map of an unmarked extension, holomorphic over the specified
open neighborhood. The inverse will only be needed for a test family. -/
structure TotalExtension (W V K L : Type*)
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
    [ChartedSpace W B] [ChartedSpace V T] [ChartedSpace K Y] [ChartedSpace L Z]
    (o : SurfaceOrientation S) (m : ∀ z, S ≃ₜ Fiber p z) (n : ∀ t, S ≃ₜ Fiber q t)
    {x : B} {y : T} (f : Fiber p x ≃ₜ Fiber q y) where
  E : Extension W V o m n f
  map : Y → Z
  hol : ∀ w, p w ∈ E.U → ContMDiffAt 𝓘(ℂ,K) 𝓘(ℂ,L) 1 map w
  agrees : ∀ (z : E.U) (w : Fiber p z.val), map w.val = (E.iso z w).val

def shift (H : TotalExtension W V K L o m n f) (a b : DirectDiffeo o) :
    TotalExtension W V K L o (remark m a) (remark n b) f where
  E := {
    U := H.E.U
    mem := H.E.mem
    base := H.E.base
    center := H.E.center
    analytic := H.E.analytic
    iso := H.E.iso
    hol := H.E.hol
    inv := H.E.inv
    atCenter := H.E.atCenter
    motion := fun z => MarkedMaps.chain (MarkedMaps.chain a (H.E.motion z)) (MarkedMaps.reverse b)
    change := by
      intro z s
      change H.E.iso z (m z.val (a.e s)) =
        n (H.E.base z.val) (b.e (b.e.symm ((H.E.motion z).e (a.e s))))
      rw [b.e.apply_symm_apply,H.E.change]
    smooth := b.inverse_smooth.comp (H.E.smooth.comp
      (contMDiff_fst.prodMk (a.smooth.comp contMDiff_snd)))
    inverseSmooth := a.inverse_smooth.comp (H.E.inverseSmooth.comp
      (contMDiff_fst.prodMk (b.smooth.comp contMDiff_snd)))
  }
  map := H.map
  hol := H.hol
  agrees := H.agrees

theorem nearby_respects (E : Extension W V o m n f)
    (hf : MarkedMaps.Respects o (m x) (n y) f) :
    ∀ᶠ z in 𝓝 x, ∃ h : z ∈ E.U,
      MarkedMaps.Respects o (m z) (n (E.base z)) (E.iso ⟨z,h⟩) := by
  let z : E.U := ⟨x,E.mem⟩
  have he : Filter.map (Subtype.val : E.U → B) (𝓝 z) = 𝓝 x :=
    E.U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq z
  rw [← he,eventually_map]
  filter_upwards [MarkedPatch.locallyConstant E.motion E.smooth E.inverseSmooth z] with w hw
  exact ⟨w.property,E.motion w,hw.symm.trans (E.markAtCenter hf),E.change w⟩

theorem imagePoint_near (hx : ∀ b, ComplexAtlas (Fiber p b))
    (hy : ∀ b, ComplexAtlas (Fiber q b))
    (hp : Continuous p)
    (H : TotalExtension W V K L o m n f)
    (hf : MarkedMaps.Respects o (m x) (n y) f) (s : Fiber p x) :
    ∀ᶠ w in 𝓝 s.val, imagePoint o hx m w = imagePoint o hy n (H.map w) := by
  have ht : Tendsto p (𝓝 s.val) (𝓝 x) := by
    simpa only [s.property] using (hp.continuousAt (x := s.val)).tendsto
  filter_upwards [ht.eventually (nearby_respects H.E hf)] with w hw
  obtain ⟨h,h₁⟩ := hw
  let z : H.E.U := ⟨p w,h⟩
  let u : Fiber p (p w) := ⟨w,rfl⟩
  rw [H.agrees z u]
  have he := congrArg Prod.snd (toPullback_fiber o hy n (H.E.base z.val) (H.E.iso z u))
  let c : Iso o (curve hx m (p w)) (curve hy n (H.E.base z.val)) :=
    ⟨H.E.iso z,H.E.hol z,H.E.inv z,h₁⟩
  exact ((point_eq (A := curve hx m (p w)) (B := curve hy n (H.E.base z.val))
    (x := u) (y := H.E.iso z u)).mpr ⟨c,rfl⟩).trans he.symm

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end


open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas


variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V L ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  (F : ι → Patch.{u,v} V o) [∀ i, ChartedSpace L (F i).X]

def TotalExtends (L : Type*) [NormedAddCommGroup L] [NormedSpace ℂ L]
    (F : ι → Patch.{u,v} V o) [∀ i, ChartedSpace L (F i).X] : Prop :=
  ∀ i j, ∀ x y, ∀ f : Fiber (F i).p x ≃ₜ Fiber (F j).p y,
    HolomorphicMap f → HolomorphicMap f.symm →
      Nonempty (TotalExtension V V L L o (F i).m (F j).m f)

theorem extends_of_total (ext : TotalExtends L F) :
    ∀ i j, Extends V V o (F i).m (F j).m := by
  intro i j x y f hf hi
  obtain ⟨H⟩ := ext i j x y f hf hi
  exact ⟨H.E⟩

theorem join_points (hp : ∀ i, Continuous (F i).p) (ext : TotalExtends L F) :
    Joinable L (TotalSpace.{u,v} o) (X := fun k : ι × DirectDiffeo o => (F k.1).X)
      (fun k => chartPoint (F k.1) k.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ x y h
  let A := F i
  let B := F j
  let C := curve A.analytic (remark A.m a) (A.p x)
  let D := curve B.analytic (remark B.m b) (B.p y)
  let s : Fiber A.p (A.p x) := ⟨x,rfl⟩
  let t : Fiber B.p (B.p y) := ⟨y,rfl⟩
  have he : pointOf o C s = pointOf o D t := congrArg Subtype.val h
  obtain ⟨k,hk⟩ := point_eq.mp he
  obtain ⟨H⟩ := ext i j (A.p x) (B.p y) k.e k.hol k.inv
  let J := shift H a b
  refine ⟨J.map,?_,J.hol x J.E.mem,?_⟩
  · exact (J.agrees ⟨_,J.E.mem⟩ s).trans ((J.E.atCenter s).trans (congrArg Subtype.val hk))
  · filter_upwards [imagePoint_near A.analytic B.analytic (hp i) J k.marked s] with z hz
    exact Subtype.ext hz

variable [∀ i, IsManifold 𝓘(ℂ,L) 1 (F i).X] [CompactSpace S] [T2Space S] {g : ℕ}

theorem total_manifold (hg : HasGenus S g) (h2 : 2 ≤ g) (hc : Centers F)
    (hp : ∀ i, Continuous (F i).p) (ext : TotalExtends L F) :
    ∃ (_t : TopologicalSpace (TotalSpace.{u,v} o)) (_c : ChartedSpace L (TotalSpace.{u,v} o)),
      IsManifold 𝓘(ℂ,L) 1 (TotalSpace.{u,v} o) ∧
      ∀ i a, LocalModel L (chartPoint (F i) a) := by
  let X := fun k : ι × DirectDiffeo o => (F k.1).X
  let _ : ∀ k, TopologicalSpace (X k) := fun k => (F k.1).topo
  let _ : ∀ k, ChartedSpace L (X k) := fun k =>
    (inferInstance : ChartedSpace L (F k.1).X)
  let _ : ∀ k, IsManifold 𝓘(ℂ,L) 1 (X k) := fun k =>
    (inferInstance : IsManifold 𝓘(ℂ,L) 1 (F k.1).X)
  obtain ⟨t,c,hm,he⟩ := join_manifolds (X := X)
    (fun k => chartPoint (F k.1) k.2) (join_points F hp ext)
    (fun k => chartPoint_injective hg h2 (F k.1) k.2) (chartPoint_cover F hc)
  exact ⟨t,c,hm,fun i a => he (i,a)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
