import NonlinearBKNMorphism.Analysis.ChernLu.GeneralCover

/-!
# The monodromy quotient for an arbitrary holomorphic action

The path-class cover and its sheet comparison are those of the
monodromy construction. The arguments for the local products require
only a homomorphism to the automorphisms of the complex fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal.General

open Filter Set NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold Topology ContDiff

universe u v w

structure Representation (K : PointedBase.{u}) where
  Y : ComplexManifold.{u}
  ρ : K.PiOne →* CategoryTheory.Aut Y

namespace Representation
variable {K : PointedBase.{u}} (L : Representation K)

def monodromy (γ : K.PiOne) : L.Y.carrier → L.Y.carrier :=
  (show ComplexManifold.HolomorphicMap L.Y L.Y from (L.ρ γ).asIso.hom).toFun

theorem monodromy_mul (γ δ : K.PiOne) (y : L.Y.carrier) :
    monodromy L (γ * δ) y = monodromy L γ (monodromy L δ y) := by
  unfold monodromy
  rw [map_mul]
  rfl

@[simp] theorem monodromy_one (y : L.Y.carrier) : monodromy L 1 y = y := by
  unfold monodromy
  rw [map_one]
  rfl

theorem monodromy_hol (γ : K.PiOne) :
    MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) (monodromy L γ) :=
  (show ComplexManifold.HolomorphicMap L.Y L.Y from (L.ρ γ).asIso.hom).holomorphic

def diagonal (a b : K.Cover × L.Y.carrier) : Prop :=
  ∃ γ : K.PiOne, b = (K.deck γ a.1, monodromy L γ a.2)

open CoverAtlas (deck_mul deck_one free transitive)

theorem exact_relation {a b : K.Cover × L.Y.carrier}
    (h : Quot.mk L.diagonal a = Quot.mk L.diagonal b) : L.diagonal a b := by
  have hh := Quot.eqvGen_exact h
  clear h
  induction hh with
  | rel _ _ h => exact h
  | refl p =>
    refine ⟨1, ?_⟩
    rw [deck_one,monodromy_one]
  | symm p q _ ih =>
    obtain ⟨γ,rfl⟩ := ih
    refine ⟨γ⁻¹,?_⟩
    change p = (K.deck γ⁻¹ (K.deck γ p.1), monodromy L γ⁻¹ (monodromy L γ p.2))
    rw [← deck_mul,← monodromy_mul,inv_mul_cancel,deck_one,monodromy_one]
  | trans p q r _ _ ih₁ ih₂ =>
    obtain ⟨γ,rfl⟩ := ih₁
    obtain ⟨δ,rfl⟩ := ih₂
    exact ⟨δ * γ,Prod.ext (deck_mul δ γ p.1).symm (monodromy_mul L δ γ p.2).symm⟩

variable {B : Type u} {R : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R] [TopologicalSpace S] [ChartedSpace B S]
    (D : CoverAtlas K B R S)

/-- The orbit space of the diagonal action. -/
def Space (_D : CoverAtlas K B R S) := Quot L.diagonal

def project (x : L.Space D) : S :=
  Quot.lift (fun a => D.base a.1.1.as) (by
    rintro a b ⟨γ,rfl⟩
    rfl) (show Quot L.diagonal from x)

def point (p : R) (y : L.Y.carrier) : L.Space D := Quot.mk L.diagonal (D.label p,y)

@[simp] theorem project_point (p : R) (y : L.Y.carrier) :
    L.project D (L.point D p y) = D.π p := rfl

theorem point_injective (p : R) : Function.Injective (L.point D p) := by
  intro a b he
  have hh : L.diagonal (D.label p,a) (D.label p,b) := exact_relation L he
  obtain ⟨γ,hγ⟩ := hh
  have hu := free γ (D.label p) (congrArg Prod.fst hγ.symm)
  subst γ
  exact (monodromy_one L a).symm.trans (congrArg Prod.snd hγ.symm)

theorem point_orbit (γ : K.PiOne) (p : R) (y : L.Y.carrier) :
    L.point D (D.move γ p) (monodromy L γ y) = L.point D p y := by
  simp only [point,CoverAtlas.move,Equiv.apply_symm_apply]
  exact (Quot.sound (r := L.diagonal) (a := (D.label p,y)) ⟨γ,rfl⟩).symm

theorem onto (x : L.Space D) : ∃ p y, L.point D p y = x := by
  refine Quot.inductionOn (show Quot L.diagonal from x) ?_
  rintro ⟨p,y⟩
  exact ⟨D.label.symm p,y, by simp only [point, D.label.apply_symm_apply]; rfl⟩

theorem at_fiber (p : R) (x : L.Space D) (h : L.project D x = D.π p) :
    ∃ y, L.point D p y = x := by
  obtain ⟨q,y,rfl⟩ := L.onto D x
  obtain ⟨γ,hγ⟩ := transitive (p := D.label q) (q := D.label p) (D.base.injective h)
  have hm : D.move γ q = p := by simp [CoverAtlas.move,hγ]
  exact ⟨monodromy L γ y,by rw [← hm, L.point_orbit D]⟩

def read (p : R) (x : L.Space D) : L.Y.carrier := by
  classical
  exact if h : L.project D x = D.π p then (L.at_fiber D p x h).choose
    else ((L.onto D x).choose_spec).choose

theorem read_inverse (p : R) (x : L.Space D) (h : L.project D x = D.π p) :
    L.point D p (L.read D p x) = x := by
  rw [read,dite_eq_left h]
  exact (L.at_fiber D p x h).choose_spec

@[simp] theorem read_point (p : R) (y : L.Y.carrier) :
    L.read D p (L.point D p y) = y :=
  L.point_injective D p (L.read_inverse D p _ rfl)


def coord (p : R) (x : L.Space D) := L.read D (D.branch p (L.project D x)) x

def frame (p : R) : PartialEquiv (L.Space D) (S × L.Y.carrier) where
  source := L.project D ⁻¹' D.sheet p
  target := D.sheet p ×ˢ univ
  toFun x := (L.project D x,L.coord D p x)
  invFun t := L.point D (D.branch p t.1) t.2
  map_source' _ h := ⟨h,mem_univ _⟩
  map_target' t h := by
    change L.project D _ ∈ D.sheet p
    rw [L.project_point D,D.sheet_proj h.1]
    exact h.1
  left_inv' x h := L.read_inverse D _ _ (D.sheet_proj h).symm
  right_inv' t h := by
    simp only [coord,L.project_point D,D.sheet_proj h.1,L.read_point D]

theorem frame_domain (p q : R) :
    ((L.frame D p).symm.trans (L.frame D q)).source = (D.sheet p ∩ D.sheet q) ×ˢ univ := by
  ext t
  change (t ∈ D.sheet p ×ˢ (univ : Set L.Y.carrier) ∧
      L.project D (L.point D (D.branch p t.1) t.2) ∈ D.sheet q) ↔ _
  rw [L.project_point D]
  constructor
  · rintro ⟨⟨hp,-⟩,hq⟩
    exact ⟨⟨hp,by rwa [D.sheet_proj hp] at hq⟩,mem_univ _⟩
  · rintro ⟨⟨hp,hq⟩,hy⟩
    exact ⟨⟨hp,hy⟩,by rwa [D.sheet_proj hp]⟩

variable [D.ContinuousDeck]

theorem transition {p q : R} {s : S} (hp : s ∈ D.sheet p) (hq : s ∈ D.sheet q) :
    ∃ γ : K.PiOne, ∀ᶠ t in 𝓝 s, ∀ y : L.Y.carrier,
      L.frame D q ((L.frame D p).symm (t,y)) = (t,monodromy L γ y) := by
  obtain ⟨γ,hγ⟩ := D.compare hp hq
  refine ⟨γ,?_⟩
  filter_upwards [hγ,(D.sheet_open p).eventually_mem hp] with t ht ht' y
  change (L.project D (L.point D (D.branch p t) y),
    L.coord D q (L.point D (D.branch p t) y)) = _
  rw [coord,L.project_point D,D.sheet_proj ht',← ht]
  exact Prod.ext rfl (L.point_injective D _ ((L.read_inverse D _ _
    (by rw [L.project_point D,Function.comp_apply,D.π_move])).trans (L.point_orbit D _ _ _).symm))


theorem overlap {p q : R} {t : S × L.Y.carrier}
    (ht : t ∈ ((L.frame D p).symm.trans (L.frame D q)).source) :
    ∃ γ : K.PiOne, L.frame D q ∘ (L.frame D p).symm =ᶠ[𝓝 t]
      fun z => (z.1,monodromy L γ z.2) := by
  rw [L.frame_domain D] at ht
  obtain ⟨γ,hγ⟩ := L.transition D ht.1.1 ht.1.2
  exact ⟨γ,((continuousAt_fst (p := t)).eventually hγ).mono fun _ h => h _⟩

def core : ChartedSpaceCore (S × L.Y.carrier) (L.Space D) where
  atlas := range (L.frame D)
  chartAt x := L.frame D (L.onto D x).choose
  mem_chart_source x := by
    obtain ⟨y,hy⟩ := (L.onto D x).choose_spec
    change L.project D x ∈ D.sheet (L.onto D x).choose
    have hp := congrArg (L.project D) hy
    rw [← hp,L.project_point D]
    exact D.sheet_center _
  chart_mem_atlas _ := mem_range_self _
  open_source := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    rw [L.frame_domain D]
    exact ((D.sheet_open _).inter (D.sheet_open _)).prod isOpen_univ
  continuousOn_toFun := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ z hz
    obtain ⟨γ,hγ⟩ := L.overlap D hz
    have h : Continuous (fun z : S × L.Y.carrier => (z.1,monodromy L γ z.2)) :=
      continuous_fst.prodMk ((monodromy_hol L γ).continuous.comp continuous_snd)
    exact (h.continuousAt.congr_of_eventuallyEq hγ).continuousWithinAt

instance topology : TopologicalSpace (L.Space D) := (L.core D).toTopologicalSpace

def chart (p : R) : OpenPartialHomeomorph (L.Space D) (S × L.Y.carrier) :=
  (L.core D).openPartialHomeomorph (L.frame D p) (mem_range_self p)

@[simp] theorem chart_source (p : R) (x : L.Space D) :
    x ∈ (L.chart D p).source ↔ L.project D x ∈ D.sheet p := Iff.rfl

@[simp] theorem chart_target (p : R) (t : S × L.Y.carrier) :
    t ∈ (L.chart D p).target ↔ t.1 ∈ D.sheet p := by
  change t ∈ D.sheet p ×ˢ univ ↔ _
  simp

theorem chart_cover (x : L.Space D) : ∃ p, x ∈ (L.chart D p).source := by
  obtain ⟨p,y,rfl⟩ := L.onto D x
  exact ⟨p,D.sheet_center p⟩

theorem continuous_project : Continuous (L.project D) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨p,hp⟩ := L.chart_cover D x
  exact ((L.chart D p).continuousAt hp).fst


instance hausdorff [T2Space S] : T2Space (L.Space D) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_contra hn
  have : (𝓝 x ⊓ 𝓝 y).NeBot := neBot_iff.mpr (by simpa [disjoint_iff] using hn)
  have hp : L.project D x = L.project D y :=
    tendsto_nhds_unique (l := 𝓝 x ⊓ 𝓝 y) (((L.continuous_project D).continuousAt (x := x)).tendsto.mono_left inf_le_left)
      (((L.continuous_project D).continuousAt (x := y)).tendsto.mono_left inf_le_right)
  obtain ⟨p,hpx⟩ := L.chart_cover D x
  have hpy : y ∈ (L.chart D p).source := by
    rw [L.chart_source D,← hp]
    exact hpx
  exact hxy ((L.chart D p).injOn hpx hpy
    (tendsto_nhds_unique (l := 𝓝 x ⊓ 𝓝 y) (((L.chart D p).continuousAt hpx).tendsto.mono_left inf_le_left)
      (((L.chart D p).continuousAt hpy).tendsto.mono_left inf_le_right)))

instance countable [SecondCountableTopology S] : SecondCountableTopology (L.Space D) := by
  obtain ⟨T,ht,hT⟩ := TopologicalSpace.isOpen_iUnion_countable D.sheet D.sheet_open
  let U (p : T) := (L.chart D p.val).source
  have := ht.to_subtype
  have : ∀ p : T, SecondCountableTopology (U p) :=
    fun p => (L.chart D p.val).toHomeomorphSourceTarget.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := U) (fun p => (L.chart D p.val).open_source)
  apply eq_univ_of_forall
  intro x
  obtain ⟨p,hp⟩ := L.chart_cover D x
  have hx : L.project D x ∈ ⋃ i ∈ T, D.sheet i := by
    rw [hT]
    exact mem_iUnion.mpr ⟨p,hp⟩
  obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,hxq⟩


omit [D.ContinuousDeck] in
theorem inverse_near (p : R) : ∀ᶠ q in 𝓝 p, ∀ y : L.Y.carrier,
    L.coord D p (L.point D q y) = y := by
  filter_upwards [D.left p] with q hq y
  rw [coord, L.project_point D, show D.branch p (D.π q) = q from hq,L.read_point D]

theorem point_near (p : R) : ∀ᶠ q in 𝓝 p, ∀ y : L.Y.carrier,
    L.point D q y = (L.chart D p).symm (D.π q,y) := by
  filter_upwards [D.left p] with q hq y
  exact congrArg (fun t => L.point D t y) hq.symm

set_option maxHeartbeats 900000 in
theorem point_continuous : Continuous (Function.uncurry (L.point D)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,y⟩
  have ht : (D.π p,y) ∈ (L.chart D p).target :=
    (L.chart_target D _ _).mpr (D.sheet_center p)
  have h : ContinuousAt (fun z : R × L.Y.carrier => (D.π z.1,z.2)) (p,y) :=
    ((D.smooth.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  refine (((L.chart D p).symm.continuousAt ht).comp (f := fun z : R × L.Y.carrier => (D.π z.1,z.2)) h).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (L.point_near D p)] with z hz
  exact hz _


/-- The topology generated by the product coordinates is precisely
the quotient topology of the diagonal monodromy identification. -/
theorem quotient : Topology.IsQuotientMap (Function.uncurry (L.point D)) := by
  rw [Topology.isQuotientMap_iff,Topology.isCoinducing_iff]
  constructor
  · intro U
    refine ⟨fun hu => isOpen_iff_mem_nhds.mpr ?_,
      fun hu => hu.preimage (L.point_continuous D)⟩
    intro x hx
    obtain ⟨p,hp⟩ := L.chart_cover D x
    have ht : ContinuousAt (fun z => (D.branch p (L.project D z),L.coord D p z)) x :=
      ((D.sheet_continuous hp).comp (L.continuous_project D).continuousAt).prodMk
        ((L.chart D p).continuousAt hp).snd
    have he : ∀ z ∈ (L.chart D p).source,
        L.point D (D.branch p (L.project D z)) (L.coord D p z) = z :=
      fun _ h => (L.chart D p).left_inv h
    have hm : (D.branch p (L.project D x),L.coord D p x) ∈
        Function.uncurry (L.point D) ⁻¹' U := by
      change L.point D _ _ ∈ U
      rw [he x hp]
      exact hx
    filter_upwards [ht (hu.mem_nhds hm),(L.chart D p).open_source.mem_nhds hp] with z hz hz'
    exact (he z hz') ▸ (show L.point D (D.branch p (L.project D z)) (L.coord D p z) ∈ U from hz)
  · intro x
    obtain ⟨p,y,h⟩ := L.onto D x
    exact ⟨(p,y),h⟩
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

local instance atlasRealModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance atlasRealTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

def localChart (p : R) (s : S) (y : L.Y.carrier) :
    OpenPartialHomeomorph (L.Space D) (B × L.Y.model) :=
  (L.chart D p).trans ((chartAt B s).prod (chartAt L.Y.model y))

instance charts : ChartedSpace (B × L.Y.model) (L.Space D) where
  atlas := {e | ∃ p s y, e = L.localChart D p s y}
  chartAt x :=
    let p := (L.chart_cover D x).choose
    L.localChart D p (L.project D x) (L.coord D p x)
  mem_chart_source x := ⟨(L.chart_cover D x).choose_spec,mem_chart_source _ _,mem_chart_source _ _⟩
  chart_mem_atlas _ := ⟨_,_,_,rfl⟩

theorem localChart_mem (p : R) (s : S) (y : L.Y.carrier) :
    L.localChart D p s y ∈ atlas (B × L.Y.model) (L.Space D) := ⟨p,s,y,rfl⟩

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S]


omit [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B] in
private theorem derivative (p q : R) (s t : S) (y z : L.Y.carrier) :
    DifferentiableOn ℂ ((L.localChart D p s y).symm.trans (L.localChart D q t z))
      ((L.localChart D p s y).symm.trans (L.localChart D q t z)).source := by
  intro w hw
  let a := chartAt B s
  let b := chartAt B t
  let c := chartAt L.Y.model y
  let d := chartAt L.Y.model z
  let u (r : B × L.Y.model) := (a.symm r.1,c.symm r.2)
  let e := L.chart D p
  let f := L.chart D q
  have hw₁ : w.1 ∈ a.target := hw.1.1.1
  have hw₂ : w.2 ∈ c.target := hw.1.1.2
  have hu : u w ∈ ((L.frame D p).symm.trans (L.frame D q)).source := ⟨hw.1.2,hw.2.1⟩
  obtain ⟨γ,hγ⟩ := L.overlap D hu
  have hm : f (e.symm (u w)) ∈ (b.prod d).source := hw.2.2
  have hx : f (e.symm (u w)) = ((u w).1,monodromy L γ (u w).2) := hγ.eq_of_nhds
  rw [hx] at hm
  have ha : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) a.symm w.1 :=
    (mdifferentiable_chart (I := 𝓘(ℂ,B)) s).symm.mdifferentiableAt hw₁
  have hc : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) c.symm w.2 :=
    (mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) y).symm.mdifferentiableAt hw₂
  have hb : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) b (a.symm w.1) :=
    (mdifferentiable_chart (I := 𝓘(ℂ,B)) t).mdifferentiableAt hm.1
  have hd : MDifferentiableAt 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) d (monodromy L γ (c.symm w.2)) :=
    (mdifferentiable_chart (I := 𝓘(ℂ,L.Y.model)) z).mdifferentiableAt hm.2
  have h₁ := mdifferentiableAt_iff_differentiableAt.mp (hb.comp w.1 ha)
  have h₂ := mdifferentiableAt_iff_differentiableAt.mp
    (hd.comp w.2 ((monodromy_hol L γ _).comp w.2 hc))
  have ht : ContinuousAt u w :=
    (ha.continuousAt.comp continuousAt_fst).prodMk (hc.continuousAt.comp continuousAt_snd)
  have hh : DifferentiableAt ℂ (fun r => (b (u r).1,d (monodromy L γ (u r).2))) w :=
    (h₁.comp w differentiableAt_fst).prodMk (h₂.comp w differentiableAt_snd)
  refine (hh.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ht.eventually hγ] with r hr
  exact congrArg (b.prod d) hr


instance complexManifold :
    IsManifold 𝓘(ℂ,B × L.Y.model) ∞ (L.Space D) := by
  have := FiniteDimensional.completeSpace ℂ (B × L.Y.model)
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,s,y,rfl⟩ ⟨q,t,z,rfl⟩
  have ho := ((L.localChart D p s y).symm.trans (L.localChart D q t z)).open_source
  exact ((MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (L.derivative D p q s t y z)).contDiffOn ho.uniqueDiffOn).mono fun _ h => h.1

instance realManifold :
    IsManifold 𝓘(ℝ,B × L.Y.model) ∞ (L.Space D) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ,B × L.Y.model)) he he').1
  exact ContDiffOn.restrict_scalars ℝ h

theorem trivialization (p : R) :
    SmoothTrivialization (B := B) (V := L.Y.model) (L.project D) (D.sheet p) (L.chart D p) where
  open_base := D.sheet_open p
  source_eq := rfl
  target_eq := rfl
  over_base _ _ := rfl
  forward_smooth s y := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (L.localChart_mem D p s y))
  inverse_smooth s y := by
    have h := contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,B × L.Y.model)) (n := ∞)
        (L.localChart_mem D p s y))
    exact h.mono fun _ hw => ⟨⟨hw.1,hw.2.1⟩,hw.2.2⟩

theorem project_hol :
    MDifferentiable 𝓘(ℂ,B × L.Y.model) 𝓘(ℂ,B) (L.project D) := by
  intro x
  obtain ⟨p,hp⟩ := L.chart_cover D x
  let s := L.project D x
  let y := L.coord D p x
  let e := L.localChart D p s y
  have hx : x ∈ e.source := ⟨hp,mem_chart_source _ _,mem_chart_source _ _⟩
  have hm : ContMDiffAt 𝓘(ℂ,B × L.Y.model) 𝓘(ℂ,B × L.Y.model) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (L.localChart_mem D p s y)) hx
  have hf : MDifferentiableAt 𝓘(ℂ,B × L.Y.model) 𝓘(ℂ,B) Prod.fst (e x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
  have hs : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) (chartAt B s).symm ((Prod.fst ∘ e) x) :=
    (mdifferentiable_chart (I := 𝓘(ℂ,B)) s).symm.mdifferentiableAt
      ((chartAt B s).map_source (mem_chart_source _ _))
  apply (hs.comp x (hf.comp x (hm.mdifferentiableAt (by simp)))).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hx] with a ha
  exact ((chartAt B s).left_inv ha.2.1).symm

theorem project_smooth :
    ContMDiff 𝓘(ℝ,B × L.Y.model) 𝓘(ℝ,B) ∞ (L.project D) :=
  Graphs.Suspension.real_smooth (L.project_hol D)

end Representation
end NonlinearBKNMorphism.ChernLu.Normal.General
