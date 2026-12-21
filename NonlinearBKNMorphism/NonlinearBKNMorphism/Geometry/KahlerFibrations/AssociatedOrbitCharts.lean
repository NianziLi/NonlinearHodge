import NonlinearBKNMorphism.Geometry.KahlerFibrations.LieFrameManifold

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


variable {B E V T S H G P : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup T] [NormedSpace ℂ T]
  [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace H] [ChartedSpace E H]
  [Group G] [TopologicalSpace G] [ChartedSpace V G] [MulAction G H]
  [TopologicalSpace P] [ChartedSpace T P]

local notation "IB" => 𝓘(ℂ,B)
local notation "J" => 𝓘(ℂ,E)
local notation "M" => 𝓘(ℂ,B × E)
local notation "U" => ModelWithCorners.prod 𝓘(ℂ,B) (𝓘(ℂ,E))
local notation "VG" => 𝓘(ℂ,V)
local notation "TP" => 𝓘(ℂ,T)

/-- A choice of pointwise principal charts and the given left action
on the model fiber. No total associated space is part of this data. -/
structure AssociatedCharts (π : PrincipalAtlas ℂ B V T S G P) (E H : Type)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace H] [ChartedSpace E H] [MulAction G H] where
  action : ContMDiff ((VG).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) ∞ (fun p : G × H => p.1 • p.2)
  dom : S → Set S
  σ : S → S → P
  τ : S → P → G
  hdom : ∀ i, IsOpen (dom i)
  cover : ∀ i, i ∈ dom i
  hs : ∀ i, ∀ s ∈ dom i, π.proj (σ i s) = s ∧ ContMDiffAt IB TP ∞ (σ i) s ∧
    ∀ g : G, τ i (π.act (σ i s,g)) = g
  ht : ∀ i p, π.proj p ∈ dom i → π.act (σ i (π.proj p),τ i p) = p ∧
    ContMDiffAt TP VG ∞ (τ i) p

namespace AssociatedCharts

variable {π : PrincipalAtlas ℂ B V T S G P} (D : AssociatedCharts π E H)

/-- The convention for the quotient is [p g,y] = [p,g y]. -/
def relation (_D : AssociatedCharts π E H) : Setoid (P × H) where
  r z w := ∃ g : G, w.1 = π.act (z.1,g) ∧ z.2 = g • w.2
  iseqv := by
    refine ⟨fun z => ⟨1,(π.rightOne z.1).symm,(one_smul _ z.2).symm⟩,?_,?_⟩
    · rintro z w ⟨g,hg,hy⟩
      exact ⟨g⁻¹,by rw [hg,π.rightMul,mul_inv_cancel,π.rightOne],by rw [hy,inv_smul_smul]⟩
    · rintro z w v ⟨g,hg,hy⟩ ⟨k,hk,hw⟩
      exact ⟨g*k,by rw [hk,hg,π.rightMul],by rw [hy,hw,mul_smul]⟩

/-- The orbit set, to be equipped with the complex atlas determined
by the principal charts. -/
structure Total (D : AssociatedCharts π E H) where
  orbit : Quotient D.relation

def q (z : P × H) : D.Total := ⟨Quotient.mk _ z⟩
def rep (x : D.Total) : P × H := x.orbit.out
def base (x : D.Total) := π.proj (D.rep x).1
def coord (i : S) (x : D.Total) : H := D.τ i (D.rep x).1 • (D.rep x).2

theorem q_rep (x : D.Total) : D.q (D.rep x) = x := congrArg Total.mk (Quotient.out_eq _)

theorem orbit_iff (z w : P × H) : D.q z = D.q w ↔
    ∃ g : G, w.1 = π.act (z.1,g) ∧ z.2 = g • w.2 := by
  constructor
  · intro h
    exact Quotient.exact (congrArg Total.orbit h)
  · intro h
    exact congrArg Total.mk (Quotient.sound h)

theorem base_q (z : P × H) : D.base (D.q z) = π.proj z.1 := by
  obtain ⟨g,hg,_⟩ := (D.orbit_iff _ _).mp (D.q_rep (D.q z)).symm
  unfold base
  rw [hg,π.over]

theorem coord_q (i : S) (z : P × H) (hz : π.proj z.1 ∈ D.dom i) :
    D.coord i (D.q z) = D.τ i z.1 • z.2 := by
  obtain ⟨g,hg,hy⟩ := (D.orbit_iff _ _).mp (D.q_rep (D.q z)).symm
  have he : D.τ i (π.act (z.1,g)) = D.τ i z.1 * g := by
    have ht := (D.ht i _ hz).1
    calc
      _ = D.τ i (π.act (π.act (D.σ i (π.proj z.1),D.τ i z.1),g)) := by rw [ht]
      _ = _ := by rw [π.rightMul,(D.hs i _ hz).2.2]
  unfold coord
  rw [hg,he,hy,mul_smul]

def lift (i : S) (z : S × H) := D.q (D.σ i z.1,z.2)

theorem lift_base (i : S) (z : S × H) (hz : z.1 ∈ D.dom i) :
    D.base (D.lift i z) = z.1 := (D.base_q _).trans (D.hs i _ hz).1

theorem lift_coord (i : S) (z : S × H) (hz : z.1 ∈ D.dom i) :
    D.coord i (D.lift i z) = z.2 := by
  have h := D.hs i _ hz
  have he : D.τ i (D.σ i z.1) = 1 := by simpa only [π.rightOne] using h.2.2 1
  unfold lift
  rw [D.coord_q i _ (show π.proj (D.σ i z.1) ∈ D.dom i from h.1.symm ▸ hz)]
  exact (congrArg (· • z.2) he).trans (one_smul G z.2)

def product (i : S) : PartialEquiv D.Total (S × H) where
  toFun x := (D.base x,D.coord i x)
  invFun := D.lift i
  source := D.base ⁻¹' D.dom i
  target := D.dom i ×ˢ univ
  map_source' _ h := ⟨h,mem_univ _⟩
  map_target' z h := by
    change D.base (D.lift i z) ∈ D.dom i
    rw [D.lift_base i z h.1]
    exact h.1
  left_inv' x hx := by
    apply Eq.trans _ (D.q_rep x)
    exact (D.orbit_iff _ _).mpr ⟨D.τ i (D.rep x).1,(D.ht i _ hx).1.symm,rfl⟩
  right_inv' z hz := Prod.ext (D.lift_base i _ hz.1) (D.lift_coord i _ hz.1)

theorem product_base (i : S) (z : S × H) (hz : z.1 ∈ D.dom i) :
    D.base ((D.product i).symm z) = z.1 := D.lift_base i z hz

theorem change_eq (i j : S) (z : S × H) (hz : z.1 ∈ D.dom i ∩ D.dom j) :
    D.product i ((D.product j).symm z) = (z.1,D.τ i (D.σ j z.1) • z.2) := by
  apply Prod.ext (D.product_base _ _ hz.2)
  exact D.coord_q i (D.σ j z.1,z.2) (show π.proj (D.σ j z.1) ∈ D.dom i from
    (D.hs j _ hz.2).1.symm ▸ hz.1)

theorem change_reg (i j : S) (z : S × H) (hz : z.1 ∈ D.dom i ∩ D.dom j) :
    ContMDiffAt U U ∞ ((D.product i) ∘ (D.product j).symm) z := by
  have h₁ := D.hs j _ hz.2
  have h₂ := D.ht i (D.σ j z.1) (by rw [h₁.1]; exact hz.1)
  have d : ContMDiffAt U VG ∞ (fun v : S × H => D.τ i (D.σ j v.1)) z :=
    (h₂.2.comp z.1 h₁.2.1).comp z contMDiffAt_fst
  have h : ContMDiffAt U U ∞ (fun v : S × H => (v.1,D.τ i (D.σ j v.1) • v.2)) z :=
    contMDiffAt_fst.prodMk ((D.action _).comp z (d.prodMk contMDiffAt_snd))
  apply h.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto z).eventually
    (((D.hdom i).inter (D.hdom j)).mem_nhds hz)] with v hv
  exact D.change_eq i j v hv

end AssociatedCharts
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
