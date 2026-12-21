import NonlinearBKNMorphism.Geometry.HodgeVariation.RestrictSurfaceTrivialization
import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedIsotopyRigidity

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedGluing

abbrev Fiber {Y B : Type*} (p : Y → B) (b : B) := {y // p y = b}
abbrev Pullback {B T Z : Type*} (q : Z → T) (φ : B → T) :=
  {w : B × Z // q w.2 = φ w.1}

variable {S B T Y Z : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
  [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T} {φ : B → T}
  [∀ b, ChartedSpace ℂ (Fiber p b)] [∀ t, ChartedSpace ℂ (Fiber q t)]
  {o : SurfaceOrientation S} {m : ∀ b, S ≃ₜ Fiber p b} {n : ∀ t, S ≃ₜ Fiber q t}

/-- A single marked biholomorphism at a point of the base. -/
structure Comparison (o : SurfaceOrientation S)
    (m : ∀ b, S ≃ₜ Fiber p b) (n : ∀ t, S ≃ₜ Fiber q t) (φ : B → T) (b : B) where
  e : Fiber p b ≃ₜ Fiber q (φ b)
  hol : HolomorphicMap e
  inv : HolomorphicMap e.symm
  mark : MarkedMaps.Respects o (m b) (n (φ b)) e

theorem unique [CompactSpace S] [T2Space Y] {g : ℕ}
    (hg : HasGenus S g) (h2 : 2 ≤ g) {b : B} (hx : ComplexAtlas (Fiber p b))
    (a c : Comparison o m n φ b) : a.e = c.e := by
  let _ : CompactSpace (Fiber p b) := (m b).compactSpace
  exact MarkedMaps.unique hx hg h2 _ _ _ _ a.hol c.inv a.mark c.mark

variable [TopologicalSpace B]
variable (a : ∀ b, Comparison o m n φ b)

def forward (y : Y) : Pullback q φ :=
  ⟨(p y, ((a (p y)).e ⟨y,rfl⟩).val),((a (p y)).e ⟨y,rfl⟩).property⟩

def backward (w : Pullback q φ) : Y :=
  ((a w.val.1).e.symm ⟨w.val.2,w.property⟩).val

omit [TopologicalSpace B] in
theorem forward_fiber (b : B) (y : Fiber p b) :
    (forward a y.val).val = (b, ((a b).e y).val) := by
  rcases y with ⟨y,rfl⟩
  rfl

omit [TopologicalSpace B] in
theorem backward_forward (y : Y) : backward a (forward a y) = y :=
  congrArg (fun z : Fiber p (p y) => z.val) ((a (p y)).e.symm_apply_apply ⟨y,rfl⟩)

omit [TopologicalSpace B] in
theorem forward_backward (w : Pullback q φ) : forward a (backward a w) = w := by
  rcases w with ⟨⟨b,z⟩,h⟩
  apply Subtype.ext
  exact (forward_fiber a b ((a b).e.symm ⟨z,h⟩)).trans
    (congrArg (fun c : Fiber q (φ b) => (b,c.val)) ((a b).e.apply_symm_apply ⟨z,h⟩))

variable {V W L : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  [ChartedSpace V B] [ChartedSpace W Y] [ChartedSpace L Z]

/-- A local holomorphic comparison over an open set D. A map back from
the pullback is represented locally by holomorphic extensions in B × Z.
No fixed choice of a representative or agreement on overlaps is required. -/
structure Piece (V W L : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup L] [NormedSpace ℂ L]
    [ChartedSpace V B] [ChartedSpace W Y] [ChartedSpace L Z]
    (o : SurfaceOrientation S) (m : ∀ b, S ≃ₜ Fiber p b)
    (n : ∀ t, S ≃ₜ Fiber q t) (φ : B → T) (D : Set B) where
  onFiber : ∀ b, b ∈ D → Comparison o m n φ b
  total : Y → Z
  eq : ∀ y, ∀ h : p y ∈ D, total y = ((onFiber (p y) h).e ⟨y,rfl⟩).val
  hol : ∀ y, p y ∈ D → ContMDiffAt 𝓘(ℂ, W) 𝓘(ℂ, L) 1 total y
  inv : ∀ w : Pullback q φ, w.val.1 ∈ D → ∃ G : B × Z → Y,
    (∀ᶠ x in 𝓝 w.val, ContMDiffAt ((𝓘(ℂ, V)).prod (𝓘(ℂ, L))) 𝓘(ℂ, W) 1 G x) ∧
    ∀ᶠ z in 𝓝 w, ∀ hz : z.val.1 ∈ D,
      G z.val = ((onFiber z.val.1 hz).e.symm ⟨z.val.2,z.property⟩).val

/-- Holomorphicity in the ambient product for the forward map and
local ambient extensions for the inverse, on the actual fiber product. -/
def IsMarkedPullback (V W L : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup L] [NormedSpace ℂ L]
    [ChartedSpace V B] [ChartedSpace W Y] [ChartedSpace L Z]
    (o : SurfaceOrientation S) (m : ∀ b, S ≃ₜ Fiber p b)
    (n : ∀ t, S ≃ₜ Fiber q t) (φ : B → T) (e : Y ≃ₜ Pullback q φ) : Prop :=
  (∀ y, (e y).val.1 = p y) ∧
  ContMDiff 𝓘(ℂ, W) ((𝓘(ℂ, V)).prod (𝓘(ℂ, L))) 1 (fun y => (e y).val) ∧
  (∀ w : Pullback q φ, ∃ G : B × Z → Y,
    (∀ᶠ x in 𝓝 w.val, ContMDiffAt ((𝓘(ℂ, V)).prod (𝓘(ℂ, L))) 𝓘(ℂ, W) 1 G x) ∧
    ∀ᶠ z in 𝓝 w, G z.val = e.symm z) ∧
  ∀ b, ∃ c : Comparison o m n φ b, ∀ y : Fiber p b, (e y.val).val.2 = (c.e y).val

/-- Local marked comparisons with the same base map glue uniquely.
The required agreement follows from the geometric genus comparison
and rigidity, without any overlap assumption on the local maps. -/
theorem glue [CompactSpace S] [T2Space Y] {g : ℕ}
    (hg : HasGenus S g) (h2 : 2 ≤ g) (hx : ∀ b, ComplexAtlas (Fiber p b))
    (hp : ContMDiff 𝓘(ℂ,W) 𝓘(ℂ,V) 1 p)
    (cov : ∀ b : B, ∃ D ∈ 𝓝 b, Nonempty (Piece V W L o m n φ D)) :
    ∃! e : Y ≃ₜ Pullback q φ, IsMarkedPullback V W L o m n φ e := by
  choose D hD hpiece using cov
  let A := fun b => Classical.choice (hpiece b)
  let a := fun b => (A b).onFiber b (mem_of_mem_nhds (hD b))
  have agree (b u) (hu : u ∈ D b) : ((A b).onFiber u hu).e = (a u).e :=
    unique hg h2 (hx u) _ _
  have hf : ContMDiff 𝓘(ℂ, W) 𝓘(ℂ, L) 1 (fun y => (forward a y).val.2) := by
    intro y
    apply ((A (p y)).hol y (mem_of_mem_nhds (hD (p y)))).congr_of_eventuallyEq
    filter_upwards [(hp.continuous.tendsto y).eventually (hD (p y))] with z hz
    rw [(A (p y)).eq z hz,agree]
    rfl
  have hpair : ContMDiff 𝓘(ℂ, W) ((𝓘(ℂ, V)).prod (𝓘(ℂ, L))) 1
      (fun y => (forward a y).val) := hp.prodMk hf
  have hb (w : Pullback q φ) : ∃ G : B × Z → Y,
      (∀ᶠ x in 𝓝 w.val, ContMDiffAt ((𝓘(ℂ, V)).prod (𝓘(ℂ, L))) 𝓘(ℂ, W) 1 G x) ∧
      ∀ᶠ z in 𝓝 w, G z.val = backward a z := by
    obtain ⟨G,hG,hg⟩ := (A w.val.1).inv w (mem_of_mem_nhds (hD w.val.1))
    refine ⟨G,hG,?_⟩
    have hfst : Continuous (fun z : Pullback q φ => z.val.1) :=
      continuous_fst.comp continuous_subtype_val
    filter_upwards [hg,(hfst.tendsto w).eventually (hD w.val.1)] with z hz hz'
    rw [hz hz',agree]
    rfl
  have cb : Continuous (backward a) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    obtain ⟨G,hG,he⟩ := hb w
    exact ((hG.self_of_nhds.continuousAt).comp continuous_subtype_val.continuousAt).congr he
  let e : Y ≃ₜ Pullback q φ := {
    toFun := forward a
    invFun := backward a
    left_inv := backward_forward a
    right_inv := forward_backward a
    continuous_toFun := hpair.continuous.subtype_mk _
    continuous_invFun := cb
  }
  refine ⟨e,⟨fun _ => rfl,hpair,hb,fun b => ⟨a b,fun y => ?_⟩⟩,?_⟩
  · exact congrArg Prod.snd (forward_fiber a b y)
  · intro e' he'
    apply Homeomorph.ext
    intro y
    obtain ⟨c,hc⟩ := he'.2.2.2 (p y)
    apply Subtype.ext
    apply Prod.ext
    · exact he'.1 y
    · have hy := hc ⟨y,rfl⟩
      rw [unique hg h2 (hx (p y)) c (a (p y))] at hy
      exact hy

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedGluing
end
