import NonlinearBKNMorphism.Geometry.HodgeVariation.FormMarkedTotalManifold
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

variable {K L ι : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [ChartedSpace K Y] [ChartedSpace L Z]
  {F : ι → Patch.{u,v} V o} [∀ i, ChartedSpace L (F i).X]

/-- Local ambient representatives of the inverse of an unmarked
induction, in the source base times the local target total space. -/
def HasInverse (H : TotalExtension W V K L o m n f) : Prop :=
  ∀ y : Y, p y = x → ∃ G : B × Z → Y, ∀ᶠ w in 𝓝 (x,H.map y),
    ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 𝓘(ℂ,K) 1 G w ∧
    ∀ z, (p z,H.map z) = w → G w = z

/-- The test family is induced locally at each point by an unmarked
deformation, including the local inverse of the total comparison. -/
def LocalInduction (W K L : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
    [ChartedSpace W B] [ChartedSpace K Y]
    (m : ∀ z, S ≃ₜ Fiber p z) (F : ι → Patch.{u,v} V o) [∀ i, ChartedSpace L (F i).X] : Prop :=
  ∀ x, ∃ i, ∃ f : Fiber p x ≃ₜ Fiber (F i).p (F i).center,
    HolomorphicMap f ∧ HolomorphicMap f.symm ∧
      ∃ H : TotalExtension W V K L o m (F i).m f, HasInverse H

variable (hx : ∀ z, ComplexAtlas (Fiber p z)) (h : LocalInduction W K L m F)

omit [IsManifold 𝓘(ℝ,W) ∞ B] in
theorem LocalInduction.baseInduced (h : LocalInduction W K L m F) (z : B) :
    InducedAt W m F z := by
  obtain ⟨i,f,hf,hi,H,_⟩ := h z
  exact ⟨i,f,hf,hi,⟨H.E⟩⟩

def image (y : Y) : TotalSpace.{u,v} o :=
  liftPoint (m := m) hx (fun z => (value hx h.baseInduced z).property) y

def toTotal (y : Y) : Pullback (base o) (value hx h.baseInduced) :=
  ⟨(p y,image hx h y),rfl⟩

theorem toTotal_bijective [CompactSpace S] [T2Space S] {g : ℕ}
    (hg : HasGenus S g) (h2 : 2 ≤ g) :
    Function.Bijective (toTotal hx h) := by
  let j : Pullback (base o) (value hx h.baseInduced) →
      Pullback (forget o) (classifier o hx m) :=
    fun z => ⟨(z.val.1,z.val.2.val),congrArg Subtype.val z.property⟩
  have hinj : Function.Injective j := by
    intro z w he
    exact Subtype.ext (Prod.ext (congrArg (fun z => z.val.1) he)
      (Subtype.ext (congrArg (fun z => z.val.2) he)))
  have hb := toPullback_bijective o hx m hg h2
  constructor
  · intro y z he
    exact hb.1 (congrArg j he)
  · intro w
    obtain ⟨y,hy⟩ := hb.2 (j w)
    exact ⟨y,hinj hy⟩

theorem local_image (x : B) (i : ι)
    {f : Fiber p x ≃ₜ Fiber (F i).p (F i).center}
    (H : TotalExtension W V K L o m (F i).m f) :
    ∀ᶠ b in 𝓝 x, ∀ y, p y = b →
      image hx h y = chartPoint (F i) (initial H.E) (H.map y) := by
  let a := initial H.E
  filter_upwards [nearby_respects (aligned H.E) (aligned_center H.E)] with b hb
  obtain ⟨hu,hm⟩ := hb
  rintro y rfl
  let z : H.E.U := ⟨p y,hu⟩
  let u : Fiber p (p y) := ⟨y,rfl⟩
  let C := curve hx m (p y)
  let D := curve (F i).analytic (remark (F i).m a) (H.E.base (p y))
  let k : Iso o C D := ⟨H.E.iso z,H.E.hol z,H.E.inv z,hm⟩
  have he : pointOf o C u = pointOf o D (H.E.iso z u) := point_eq.mpr ⟨k,rfl⟩
  rw [H.agrees z u]
  exact Subtype.ext (he.trans (chartPoint_fiber (F i) a _ (H.E.iso z u)).symm)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
