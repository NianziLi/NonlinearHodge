import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism

/-!
# Product coordinates on the monodromy quotient

The space of path classes is equipped with smooth local inverses to
its endpoint map. In addition the deck action is continuous. On any
overlap the two local branches differ by one locally constant deck
transformation. Thus the diagonal quotient carries a genuine atlas
with holomorphic changes in the fiber direction.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open Filter Set
namespace NonlinearBKNMorphism.Graphs.Suspension

universe u w v
local instance quotientRealModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance quotientRealTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {K : KahlerBase.{u}} {B : Type u} {R : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R] [TopologicalSpace S] [ChartedSpace B S]

namespace CoverAtlas
variable (D : CoverAtlas K B R S)

def move (γ : K.PiOne) (p : R) := D.label.symm (K.deck γ (D.label p))

class ContinuousDeck (D : CoverAtlas K B R S) : Prop where
  continuous : ∀ γ : K.PiOne, Continuous (D.move γ)


@[simp] theorem π_move (γ : K.PiOne) (p : R) : D.π (D.move γ p) = D.π p := by
  simp only [π,move,Equiv.apply_symm_apply]
  rfl

def sheet (p : R) := interior {s | D.π (D.branch p s) = s ∧ ContinuousAt (D.branch p) s}

theorem sheet_open (p : R) : IsOpen (D.sheet p) := isOpen_interior

theorem sheet_center (p : R) : D.π p ∈ D.sheet p := by
  apply mem_interior_iff_mem_nhds.mpr
  obtain ⟨U,hU,hopen,hu⟩ := mem_nhds_iff.mp (D.left p)
  have ht : Tendsto (D.branch p) (𝓝 (D.π p)) (𝓝 p) := by
    have he : D.branch p (D.π p) = p := D.center p
    simpa only [he] using (show Tendsto (D.branch p) (𝓝 (D.π p)) (𝓝 (D.branch p (D.π p)))
      from (D.local_smooth p).continuousAt)
  filter_upwards [D.right p,ht.eventually (hopen.eventually_mem hu)] with s hs hs'
  have he : D.π (D.branch p s) = s := hs
  have hv := (D.local_smooth (D.branch p s)).continuousAt
  have hr := D.right (D.branch p s)
  change ContinuousAt _ (D.π (D.branch p s)) at hv
  change ∀ᶠ t in 𝓝 (D.π (D.branch p s)), D.π (D.branch (D.branch p s) t) = t at hr
  rw [he] at hv hr
  have h₁ : D.branch (D.branch p s) s = D.branch p s := by
    simpa only [he] using (show D.branch (D.branch p s) (D.π (D.branch p s)) = _ from D.center _)
  refine ⟨hs,hv.congr_of_eventuallyEq ?_⟩
  filter_upwards [hr,hv.eventually (hopen.eventually_mem (h₁.symm ▸ hs'))] with t ht₁ ht₂
  exact (congrArg (D.branch p) ht₁.symm).trans (hU ht₂)

theorem sheet_proj {s : S} {p : R} (h : s ∈ D.sheet p) :
    D.π (D.branch p s) = s := (interior_subset h).1

theorem sheet_continuous {s : S} {p : R} (h : s ∈ D.sheet p) :
    ContinuousAt (D.branch p) s := (interior_subset h).2

theorem compare [D.ContinuousDeck] {s : S} {p q : R}
    (hp : s ∈ D.sheet p) (hq : s ∈ D.sheet q) :
    ∃ γ : K.PiOne, D.move γ ∘ D.branch p =ᶠ[𝓝 s] D.branch q := by
  have he := (D.sheet_proj hp).trans (D.sheet_proj hq).symm
  obtain ⟨γ,hγ⟩ := transitive (D.base.injective he)
  have ha : D.move γ (D.branch p s) = D.branch q s := by simp [move,hγ]
  have ht : Tendsto (D.move γ ∘ D.branch p) (𝓝 s) (𝓝 (D.branch q s)) := by
    rw [← ha]
    exact (ContinuousDeck.continuous γ).continuousAt.comp (D.sheet_continuous hp)
  have hb : Tendsto (D.branch q) (𝓝 s) (𝓝 (D.branch q s)) := D.sheet_continuous hq
  refine ⟨γ,?_⟩
  filter_upwards [ht.eventually (D.left _),hb.eventually (D.left _),
    (D.sheet_open p).eventually_mem hp,(D.sheet_open q).eventually_mem hq] with t ht₁ ht₂ hp' hq'
  have he' : D.π ((D.move γ ∘ D.branch p) t) = D.π (D.branch q t) := by
    rw [Function.comp_apply, D.π_move, D.sheet_proj hp', D.sheet_proj hq']
  exact ht₁.symm.trans ((congrArg (D.branch (D.branch q s)) he').trans ht₂)


open CategoryTheory

theorem deck_mul (γ δ : K.PiOne) (p : K.Cover) :
    K.deck (γ * δ) p = K.deck γ (K.deck δ p) := by
  have h := Category.assoc γ.asIso.inv δ.asIso.inv p.2
  exact congrArg (fun t => (Sigma.mk p.1 t : K.Cover)) h

theorem deck_one (p : K.Cover) : K.deck 1 p = p := by
  change (Sigma.mk p.1 (𝟙 _ ≫ p.2) : K.Cover) = p
  simp

theorem free (γ : K.PiOne) (p : K.Cover) (he : K.deck γ p = p) : γ = 1 := by
  have h₁ : γ.asIso.inv ≫ p.2 = p.2 := sigma_mk_injective he
  have h₂ : γ.asIso.inv = 𝟙 _ := (cancel_mono p.2).mp (by rw [h₁,Category.id_comp])
  apply Aut.ext
  apply Iso.ext
  change γ.asIso.hom = 𝟙 _
  have h₃ := γ.asIso.hom_inv_id
  rw [h₂,Category.comp_id] at h₃
  exact h₃

variable (L : ReductiveOfKahlerType K)

def monodromy (γ : K.PiOne) : L.Y.carrier → L.Y.carrier := L.act (L.ρ γ)

theorem monodromy_mul (γ δ : K.PiOne) (y : L.Y.carrier) :
    monodromy L (γ * δ) y = monodromy L γ (monodromy L δ y) := by
  unfold monodromy ReductiveOfKahlerType.act
  rw [map_mul,map_mul]
  rfl

@[simp] theorem monodromy_one (y : L.Y.carrier) : monodromy L 1 y = y := by
  unfold monodromy ReductiveOfKahlerType.act
  rw [map_one,map_one]
  rfl

theorem monodromy_hol (γ : K.PiOne) :
    MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) (monodromy L γ) :=
  (show ComplexManifold.HolomorphicMap L.Y L.Y from (L.action (L.ρ γ)).asIso.hom).holomorphic

theorem exact_relation {a b : K.Cover × L.Y.carrier}
    (h : Quot.mk L.diagonal a = Quot.mk L.diagonal b) : L.diagonal a b := by
  have hh := Quot.eqvGen_exact h
  clear h
  induction hh with
  | rel _ _ h => exact h
  | refl p =>
    refine ⟨1, ?_⟩
    change p = (K.deck 1 p.1, monodromy L 1 p.2)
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


/-- The original diagonal quotient, distinguished by its covering atlas. -/
def Space (_D : CoverAtlas K B R S) (L : ReductiveOfKahlerType K) := L.Total

def identity : L.Total ≃ D.Space L := Equiv.refl _

def project (x : D.Space L) : S := D.base (L.projection ((D.identity L).symm x)).as

abbrev point := D.display (D.identity L)

@[simp] theorem project_point (p : R) (y : L.Y.carrier) :
    D.project L (D.point L p y) = D.π p := rfl

theorem point_injective (p : R) : Function.Injective (D.point L p) := by
  intro a b he
  have hh : L.diagonal (D.label p,a) (D.label p,b) := exact_relation L he
  obtain ⟨γ,hγ⟩ := hh
  have hu := free γ (D.label p) (congrArg Prod.fst hγ.symm)
  subst γ
  exact (monodromy_one L a).symm.trans (congrArg Prod.snd hγ.symm)

theorem point_orbit (γ : K.PiOne) (p : R) (y : L.Y.carrier) :
    D.point L (D.move γ p) (monodromy L γ y) = D.point L p y := by
  simp only [point,display,move,Equiv.apply_symm_apply]
  exact congrArg (D.identity L) (Quot.sound (r := L.diagonal) (a := (D.label p,y)) ⟨γ,rfl⟩).symm

theorem onto (x : D.Space L) : ∃ p y, D.point L p y = x := by
  obtain ⟨z,rfl⟩ := (D.identity L).surjective x
  refine Quot.inductionOn z ?_
  rintro ⟨p,y⟩
  refine ⟨D.label.symm p,y,?_⟩
  simp only [point,display,D.label.apply_symm_apply]
  rfl

theorem at_fiber (p : R) (x : D.Space L) (h : D.project L x = D.π p) :
    ∃ y, D.point L p y = x := by
  obtain ⟨q,y,rfl⟩ := D.onto L x
  obtain ⟨γ,hγ⟩ := transitive (p := D.label q) (q := D.label p) (D.base.injective h)
  have hm : D.move γ q = p := by simp [move,hγ]
  exact ⟨monodromy L γ y,by rw [← hm, D.point_orbit]⟩

def read (p : R) (x : D.Space L) : L.Y.carrier := by
  classical
  exact if h : D.project L x = D.π p then (D.at_fiber L p x h).choose
    else ((D.onto L x).choose_spec).choose

theorem read_inverse (p : R) (x : D.Space L) (h : D.project L x = D.π p) :
    D.point L p (D.read L p x) = x := by
  rw [read,dite_eq_left h]
  exact (D.at_fiber L p x h).choose_spec

@[simp] theorem read_point (p : R) (y : L.Y.carrier) :
    D.read L p (D.point L p y) = y :=
  D.point_injective L p (D.read_inverse L p _ rfl)


def coord (p : R) (x : D.Space L) := D.read L (D.branch p (D.project L x)) x

def frame (p : R) : PartialEquiv (D.Space L) (S × L.Y.carrier) where
  source := D.project L ⁻¹' D.sheet p
  target := D.sheet p ×ˢ univ
  toFun x := (D.project L x,D.coord L p x)
  invFun t := D.point L (D.branch p t.1) t.2
  map_source' _ h := ⟨h,mem_univ _⟩
  map_target' t h := by
    change D.project L _ ∈ D.sheet p
    rw [D.project_point,D.sheet_proj h.1]
    exact h.1
  left_inv' x h := D.read_inverse L _ _ (D.sheet_proj h).symm
  right_inv' t h := by
    simp only [coord,D.project_point,D.sheet_proj h.1,D.read_point]

theorem frame_domain (p q : R) :
    ((D.frame L p).symm.trans (D.frame L q)).source = (D.sheet p ∩ D.sheet q) ×ˢ univ := by
  ext t
  change (t ∈ D.sheet p ×ˢ (univ : Set L.Y.carrier) ∧
      D.project L (D.point L (D.branch p t.1) t.2) ∈ D.sheet q) ↔ _
  rw [D.project_point]
  constructor
  · rintro ⟨⟨hp,-⟩,hq⟩
    exact ⟨⟨hp,by rwa [D.sheet_proj hp] at hq⟩,mem_univ _⟩
  · rintro ⟨⟨hp,hq⟩,hy⟩
    exact ⟨⟨hp,hy⟩,by rwa [D.sheet_proj hp]⟩

variable [D.ContinuousDeck]

theorem transition {p q : R} {s : S} (hp : s ∈ D.sheet p) (hq : s ∈ D.sheet q) :
    ∃ γ : K.PiOne, ∀ᶠ t in 𝓝 s, ∀ y : L.Y.carrier,
      D.frame L q ((D.frame L p).symm (t,y)) = (t,monodromy L γ y) := by
  obtain ⟨γ,hγ⟩ := D.compare hp hq
  refine ⟨γ,?_⟩
  filter_upwards [hγ,(D.sheet_open p).eventually_mem hp] with t ht ht' y
  change (D.project L (D.point L (D.branch p t) y),
    D.coord L q (D.point L (D.branch p t) y)) = _
  rw [coord,D.project_point,D.sheet_proj ht',← ht]
  exact Prod.ext rfl (D.point_injective L _ ((D.read_inverse L _ _
    (by rw [D.project_point,Function.comp_apply,D.π_move])).trans (D.point_orbit L _ _ _).symm))


theorem overlap {p q : R} {t : S × L.Y.carrier}
    (ht : t ∈ ((D.frame L p).symm.trans (D.frame L q)).source) :
    ∃ γ : K.PiOne, D.frame L q ∘ (D.frame L p).symm =ᶠ[𝓝 t]
      fun z => (z.1,monodromy L γ z.2) := by
  rw [D.frame_domain] at ht
  obtain ⟨γ,hγ⟩ := D.transition L ht.1.1 ht.1.2
  exact ⟨γ,((continuousAt_fst (p := t)).eventually hγ).mono fun _ h => h _⟩

def core : ChartedSpaceCore (S × L.Y.carrier) (D.Space L) where
  atlas := range (D.frame L)
  chartAt x := D.frame L (D.onto L x).choose
  mem_chart_source x := by
    obtain ⟨y,hy⟩ := (D.onto L x).choose_spec
    change D.project L x ∈ D.sheet (D.onto L x).choose
    have hp := congrArg (D.project L) hy
    rw [← hp,D.project_point]
    exact D.sheet_center _
  chart_mem_atlas _ := mem_range_self _
  open_source := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    rw [D.frame_domain]
    exact ((D.sheet_open _).inter (D.sheet_open _)).prod isOpen_univ
  continuousOn_toFun := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ z hz
    obtain ⟨γ,hγ⟩ := D.overlap L hz
    have h : Continuous (fun z : S × L.Y.carrier => (z.1,monodromy L γ z.2)) :=
      continuous_fst.prodMk ((monodromy_hol L γ).continuous.comp continuous_snd)
    exact (h.continuousAt.congr_of_eventuallyEq hγ).continuousWithinAt

instance topology : TopologicalSpace (D.Space L) := (D.core L).toTopologicalSpace

def chart (p : R) : OpenPartialHomeomorph (D.Space L) (S × L.Y.carrier) :=
  (D.core L).openPartialHomeomorph (D.frame L p) (mem_range_self p)

@[simp] theorem chart_source (p : R) (x : D.Space L) :
    x ∈ (D.chart L p).source ↔ D.project L x ∈ D.sheet p := Iff.rfl

@[simp] theorem chart_target (p : R) (t : S × L.Y.carrier) :
    t ∈ (D.chart L p).target ↔ t.1 ∈ D.sheet p := by
  change t ∈ D.sheet p ×ˢ univ ↔ _
  simp

theorem chart_cover (x : D.Space L) : ∃ p, x ∈ (D.chart L p).source := by
  obtain ⟨p,y,rfl⟩ := D.onto L x
  exact ⟨p,D.sheet_center p⟩

theorem continuous_project : Continuous (D.project L) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨p,hp⟩ := D.chart_cover L x
  exact ((D.chart L p).continuousAt hp).fst


instance hausdorff [T2Space S] : T2Space (D.Space L) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_contra hn
  have : (𝓝 x ⊓ 𝓝 y).NeBot := neBot_iff.mpr (by simpa [disjoint_iff] using hn)
  have hp : D.project L x = D.project L y :=
    tendsto_nhds_unique (l := 𝓝 x ⊓ 𝓝 y) (((D.continuous_project L).continuousAt (x := x)).tendsto.mono_left inf_le_left)
      (((D.continuous_project L).continuousAt (x := y)).tendsto.mono_left inf_le_right)
  obtain ⟨p,hpx⟩ := D.chart_cover L x
  have hpy : y ∈ (D.chart L p).source := by
    rw [D.chart_source,← hp]
    exact hpx
  exact hxy ((D.chart L p).injOn hpx hpy
    (tendsto_nhds_unique (l := 𝓝 x ⊓ 𝓝 y) (((D.chart L p).continuousAt hpx).tendsto.mono_left inf_le_left)
      (((D.chart L p).continuousAt hpy).tendsto.mono_left inf_le_right)))

instance countable [SecondCountableTopology S] : SecondCountableTopology (D.Space L) := by
  obtain ⟨T,ht,hT⟩ := TopologicalSpace.isOpen_iUnion_countable D.sheet D.sheet_open
  let U (p : T) := (D.chart L p.val).source
  have := ht.to_subtype
  have : ∀ p : T, SecondCountableTopology (U p) :=
    fun p => (D.chart L p.val).toHomeomorphSourceTarget.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := U) (fun p => (D.chart L p.val).open_source)
  apply eq_univ_of_forall
  intro x
  obtain ⟨p,hp⟩ := D.chart_cover L x
  have hx : D.project L x ∈ ⋃ i ∈ T, D.sheet i := by
    rw [hT]
    exact mem_iUnion.mpr ⟨p,hp⟩
  obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,hxq⟩


omit [D.ContinuousDeck] in
theorem inverse_near (p : R) : ∀ᶠ q in 𝓝 p, ∀ y : L.Y.carrier,
    D.coord L p (D.point L q y) = y := by
  filter_upwards [D.left p] with q hq y
  rw [coord, D.project_point, show D.branch p (D.π q) = q from hq,D.read_point]

theorem point_near (p : R) : ∀ᶠ q in 𝓝 p, ∀ y : L.Y.carrier,
    D.point L q y = (D.chart L p).symm (D.π q,y) := by
  filter_upwards [D.left p] with q hq y
  exact congrArg (fun t => D.point L t y) hq.symm

set_option maxHeartbeats 900000 in
theorem point_continuous : Continuous (Function.uncurry (D.point L)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,y⟩
  have ht : (D.π p,y) ∈ (D.chart L p).target :=
    (D.chart_target _ _ _).mpr (D.sheet_center p)
  have h : ContinuousAt (fun z : R × L.Y.carrier => (D.π z.1,z.2)) (p,y) :=
    ((D.smooth.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  refine (((D.chart L p).symm.continuousAt ht).comp (f := fun z : R × L.Y.carrier => (D.π z.1,z.2)) h).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (D.point_near L p)] with z hz
  exact hz _


/-- The topology generated by the product coordinates is precisely
the quotient topology of the diagonal monodromy identification. -/
theorem quotient : Topology.IsQuotientMap (Function.uncurry (D.point L)) := by
  rw [Topology.isQuotientMap_iff,Topology.isCoinducing_iff]
  constructor
  · intro U
    refine ⟨fun hu => isOpen_iff_mem_nhds.mpr ?_,
      fun hu => hu.preimage (D.point_continuous L)⟩
    intro x hx
    obtain ⟨p,hp⟩ := D.chart_cover L x
    have ht : ContinuousAt (fun z => (D.branch p (D.project L z),D.coord L p z)) x :=
      ((D.sheet_continuous hp).comp (D.continuous_project L).continuousAt).prodMk
        ((D.chart L p).continuousAt hp).snd
    have he : ∀ z ∈ (D.chart L p).source,
        D.point L (D.branch p (D.project L z)) (D.coord L p z) = z :=
      fun _ h => (D.chart L p).left_inv h
    have hm : (D.branch p (D.project L x),D.coord L p x) ∈
        Function.uncurry (D.point L) ⁻¹' U := by
      change D.point L _ _ ∈ U
      rw [he x hp]
      exact hx
    filter_upwards [ht (hu.mem_nhds hm),(D.chart L p).open_source.mem_nhds hp] with z hz hz'
    exact (he z hz') ▸ (show D.point L (D.branch p (D.project L z)) (D.coord L p z) ∈ U from hz)
  · intro x
    obtain ⟨p,y,h⟩ := D.onto L x
    exact ⟨(p,y),h⟩

end CoverAtlas
end NonlinearBKNMorphism.Graphs.Suspension
