import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledAtlasCore

/-!
# Frames above the elliptic universal cover

The lifted frames are maps into the total space of the descended bundle.
A lattice translation and a change of base frame give the same point of
this total space precisely when the prescribed transition matrix is applied.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "B" => (ModelWithCorners.prod J J)
local notation "F" => (ℂ × ℂ)
local notation "K" => (ModelWithCorners.prod B 𝓘(ℂ,F))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

theorem center_mem (z : ℂ) : z ∈ (Square.chart z).target :=
  (Square.covering.isLocalHomeomorph Square.π Square.lattice).self_mem_localInverseAt_target

theorem projection_mem {z a : ℂ} (h : z ∈ (Square.chart a).target) :
    Square.π z ∈ (Square.chart a).source := by
  rw [← Square.chart_symm a]
  exact (Square.chart a).map_target h

theorem chart_reads {z a : ℂ} (h : z ∈ (Square.chart a).target) :
    Square.chart a (Square.π z) = z := by
  rw [← Square.chart_symm a]
  exact (Square.chart a).right_inv h

theorem projection_add {c : ℂ} (hc : c ∈ Square.lattice) (z : ℂ) :
    Square.π (z+c) = Square.π z := by
  have e : Square.π c = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hc
  rw [map_add,e,add_zero]

theorem projection_hol : ContMDiff J J ∞ Square.π := by
  intro z
  rw [← Square.chart_symm z]
  exact contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas ⟨z,rfl⟩) (center_mem z)

namespace Atlas
variable (A : Atlas S)

/-- The coordinate vector in frame `i` over the lifted point `(s,z)`. -/
def frame (i s : S) (z : ℂ) : F →ₗ[ℂ] A.core.Fiber (s,Square.π z) :=
  (A.matrix (i,z) (A.core.indexAt (s,Square.π z)) (s,Square.π z)).toLinearMap

theorem frame_eq (i s : S) (z : ℂ) (v : F) :
    A.frame i s z v =
      A.matrix (i,z) (A.core.indexAt (s,Square.π z)) (s,Square.π z) v := rfl

def vector (i s : S) (z : ℂ) (v : F) : A.core.TotalSpace :=
  ⟨(s,Square.π z),A.frame i s z v⟩

theorem vector_proj (i s : S) (z : ℂ) (v : F) : (A.vector i s z v).proj = (s,Square.π z) :=
  rfl

theorem read_vector (i j s : S) (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    (a z : ℂ) (ha : Square.π z ∈ (Square.chart a).source) (v : F) :
    A.core.localTriv (j,a) (A.vector i s z v) =
      ((s,Square.π z),A.change i j (Square.chart a (Square.π z) - z) s z v) := by
  let x : S × Square.Torus := (s,Square.π z)
  have h₁ : x ∈ A.domain (i,z) := ⟨hi,projection_mem (center_mem z)⟩
  have h₂ : x ∈ A.domain (A.core.indexAt x) := A.core.mem_baseSet_at x
  have h₃ : x ∈ A.domain (j,a) := ⟨hj,ha⟩
  apply Prod.ext
  · rfl
  change A.matrix (A.core.indexAt x) (j,a) x (A.matrix (i,z) (A.core.indexAt x) x v) =
    A.change i j (Square.chart a (Square.π z) - z) s z v
  rw [A.matrix_comp _ _ _ _ ⟨⟨h₁,h₂⟩,h₃⟩]
  simp only [matrix_apply,period,x,chart_reads (center_mem z)]

theorem read_same (i s : S) (hi : s ∈ A.U i) (a z : ℂ)
    (ha : z ∈ (Square.chart a).target) (v : F) :
    A.core.localTriv (i,a) (A.vector i s z v) = ((s,Square.π z),v) := by
  rw [A.read_vector i i s hi hi a z (projection_mem ha),chart_reads ha,sub_self,A.identity i s hi]

theorem frame_injective (i s : S) (hi : s ∈ A.U i) (z : ℂ) :
    Function.Injective (A.frame i s z) := by
  intro v w he
  have h : A.vector i s z v = A.vector i s z w := by unfold vector; rw [he]
  have h' := congrArg (A.core.localTriv (i,z)) h
  rw [A.read_same _ _ hi _ _ (center_mem z),A.read_same _ _ hi _ _ (center_mem z)] at h'
  exact (Prod.mk.inj h').2

theorem frame_surjective (i s : S) (hi : s ∈ A.U i) (z : ℂ) :
    Function.Surjective (A.frame i s z) := by
  let x : S × Square.Torus := (s,Square.π z)
  have h₁ : x ∈ A.domain (i,z) := ⟨hi,projection_mem (center_mem z)⟩
  have h₂ : x ∈ A.domain (A.core.indexAt x) := A.core.mem_baseSet_at x
  intro v
  refine ⟨A.matrix (A.core.indexAt x) (i,z) x v,?_⟩
  exact (A.matrix_comp _ _ _ _ ⟨⟨h₂,h₁⟩,h₂⟩ v).trans (A.matrix_self _ _ h₂ v)

def frameEquiv (i s : S) (hi : s ∈ A.U i) (z : ℂ) : F ≃ₗ[ℂ] A.core.Fiber (s,Square.π z) :=
  LinearEquiv.ofBijective (A.frame i s z) ⟨A.frame_injective i s hi z,A.frame_surjective i s hi z⟩

/-- The descent relation as an equality of points, without transports of fibres. -/
theorem vector_change (i j s : S) (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    (c : ℂ) (hc : c ∈ Square.lattice) (z : ℂ) (v : F) :
    A.vector j s (z+c) (A.change i j c s z v) = A.vector i s z v := by
  let e := A.core.localTriv (j,z+c)
  have h := projection_mem (center_mem (z+c))
  have h' : Square.π z ∈ (Square.chart (z+c)).source := by rwa [← projection_add hc z]
  apply e.toOpenPartialHomeomorph.injOn
  · exact show (s,Square.π (z+c)) ∈ A.domain (j,z+c) from ⟨hj,h⟩
  · exact show (s,Square.π z) ∈ A.domain (j,z+c) from ⟨hj,h'⟩
  change e _ = e _
  unfold e
  rw [A.read_same _ _ hj _ _ (center_mem (z+c)),A.read_vector _ _ _ hi hj _ _ h',
    ← projection_add hc z,chart_reads (center_mem (z+c)),add_sub_cancel_left]

theorem vector_change_iff (i j s : S) (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    (c : ℂ) (hc : c ∈ Square.lattice) (z : ℂ) (v w : F) :
    A.vector j s (z+c) w = A.vector i s z v ↔ w = A.change i j c s z v := by
  rw [← A.vector_change i j s hi hj c hc z v]
  refine ⟨fun e => ?_,fun e => by rw [e]⟩
  have h := congrArg (A.core.localTriv (j,z+c)) e
  rw [A.read_same _ _ hj _ _ (center_mem (z+c)),A.read_same _ _ hj _ _ (center_mem (z+c))] at h
  exact (Prod.mk.inj h).2

/-- Every point of the descended bundle comes from a lifted frame. -/
theorem vector_cover (p : A.core.TotalSpace) :
    ∃ s z v, A.vector s s z v = p := by
  rcases p with ⟨⟨s,q⟩,w⟩
  obtain ⟨z,rfl⟩ := Square.covering.surjective q
  obtain ⟨v,rfl⟩ := A.frame_surjective s s (A.mem s) z w
  exact ⟨s,z,v,rfl⟩

/-- There are no additional identifications between the lifted frames. -/
theorem vector_eq_iff (i j s t : S) (hi : s ∈ A.U i) (hj : t ∈ A.U j)
    (z z' : ℂ) (v w : F) :
    A.vector j t z' w = A.vector i s z v ↔
      t = s ∧ ∃ c ∈ Square.lattice, z' = z+c ∧ w = A.change i j c s z v := by
  constructor
  · intro h
    have hp : (t,Square.π z') = (s,Square.π z) := congrArg A.core.proj h
    obtain ⟨rfl,he⟩ := Prod.mk.inj hp
    have hc : z' - z ∈ Square.lattice := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change Square.π (z' - z) = 0
      rw [map_sub,he,sub_self]
    refine ⟨rfl,z'-z,hc,(add_sub_cancel _ _).symm,?_⟩
    apply (A.vector_change_iff i j t hi hj (z'-z) hc z v w).mp
    rwa [add_sub_cancel]
  · rintro ⟨rfl,c,hc,rfl,rfl⟩
    exact A.vector_change _ _ _ hi hj _ hc _ _

/-- Joint holomorphy in the two base coordinates and the vector. -/
theorem vector_hol (i s : S) (hi : s ∈ A.U i) (z : ℂ) (v : F) :
    ContMDiffAt K K ∞ (fun p : (S × ℂ) × F => A.vector i p.1.1 p.1.2 p.2) ((s,z),v) := by
  let e := A.core.localTriv (i,z)
  let f := fun p : (S × ℂ) × F => A.vector i p.1.1 p.1.2 p.2
  let p := ((s,z),v)
  have h₀ : f p ∈ e.source :=
    show (s,Square.π z) ∈ A.domain (i,z) from ⟨hi,projection_mem (center_mem z)⟩
  let : MemTrivializationAtlas e := ⟨(i,z),rfl⟩
  have h₁ : ContMDiffAt K B ∞ Prod.fst p := contMDiffAt_fst
  have h₂ : ContMDiffAt K 𝓘(ℂ,F) ∞ Prod.snd p := contMDiffAt_snd
  change ContMDiffAt K K ∞ f p
  apply (e.contMDiffAt_iff h₀).mpr
  refine ⟨h₁.fst.prodMk ((projection_hol _).comp p h₁.snd),?_⟩
  apply h₂.congr_of_eventuallyEq
  filter_upwards [h₁.fst.continuousAt.eventually ((A.isOpen i).eventually_mem hi),
    h₁.snd.continuousAt.eventually ((Square.chart z).open_target.eventually_mem (center_mem z))]
    with y hy hz
  exact congrArg Prod.snd (A.read_same i y.1.1 hy z y.1.2 hz y.2)

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
