import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiLocal
import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiComposite
import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiScalar
import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiChern

/-!
# The Calabi form dominates the base and the radial differential

The horizontal error is controlled by the upper bound on Chern curvature.
The vertical term is strictly positive on nonzero vertical vectors even at
the zero section. Its radial part controls an unbounded function.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Calabi

open Filter Set
open scoped Manifold ContDiff Topology

variable {B D V S T : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D] [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace T] [ChartedSpace D T]

local notation "IB" => 𝓘(ℝ,B)
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,B × V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "JB" => 𝓘(ℂ,B)
local notation "JD" => 𝓘(ℂ,D)
local notation "JE" => 𝓘(ℂ,B × V)

set_option maxHeartbeats 850000

variable {p : T → S} {r : T → ℝ} {Ω : TwoForm B S} {c : ℝ}

variable (D) in
/-- The form in the normalization dᶜf = −df ∘ J. -/
def form (p : T → S) (r : T → ℝ) (Ω : TwoForm B S) (c : ℝ) : TwoForm D T :=
  ddc D (φ ∘ r) + (1 + 8*c) • pullTwo D p Ω

private theorem base_nonneg (g : Hermitian (complexJ B S) Ω) (s : S)
    (ξ : TangentSpace IB s) : 0 ≤ diagonal (complexJ B S) Ω ⟨s,ξ⟩ := by
  by_cases h : ξ = 0
  · subst ξ
    have h₀ := diagonal_smul (complexJ B S) Ω s 0 0
    rw [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at h₀
    exact h₀.ge
  exact (g.2.2 ⟨s,ξ⟩ h).le

namespace Bounded
variable (h : Bounded B D V p r Ω c)

include h

theorem pseudo : PseudoHolomorphic (complexJ D T) (complexJ B S) p :=
  pseudoHolomorphic_of_smooth h.hol (smooth_of_complex h.hol)

theorem radial_smooth : ContMDiff ID IR ∞ (ρ ∘ r) :=
  fun t => (ρ_smooth (h.nonneg t)).comp_contMDiffAt (h.smooth t)

theorem potential_smooth : ContMDiff ID IR ∞ (φ ∘ r) :=
  fun t => (φ_smooth (h.nonneg t)).comp_contMDiffAt (h.smooth t)

variable [IsManifold 𝓘(ℂ,D) ∞ T] [IsManifold 𝓘(ℝ,D) ∞ T]

theorem form_regular (g : Hermitian (complexJ B S) Ω) (hc : ClosedTwo Ω) :
    SmoothTwo (form D p r Ω c) ∧ ClosedTwo (form D p r Ω c) ∧
    TypeEleven (complexJ D T) (form D p r Ω c) := by
  have hp := smooth_of_complex h.hol
  obtain ⟨hs,hc',ht⟩ := ddc_regular h.potential_smooth
  exact ⟨hs.addScaled (SmoothTwo.pull hp g.1) _,hc'.addScaled (ClosedTwo.pull hp hc) hs (SmoothTwo.pull hp g.1) _,
    ht.addScaled (TypeEleven.pull h.pseudo g.2.1) _⟩

theorem estimate (g : Hermitian (complexJ B S) Ω) (hc : 0 ≤ c) (t : T) (v : D) :
    diagonal (complexJ D T) (pullTwo D p Ω) ⟨t,v⟩ +
      (show ℝ from mfderiv ID IR (ρ ∘ r) t v)^2 ≤
        diagonal (complexJ D T) (form D p r Ω c) ⟨t,v⟩ ∧
    (v ≠ 0 → 0 < diagonal (complexJ D T) (form D p r Ω c) ⟨t,v⟩) := by
  obtain ⟨e,ht,hc'⟩ := h.exists_frame t
  have ha : (e.total t).1 ∈ e.base.target := by
    rw [e.first _ ht]
    exact e.base.map_source (e.above ht)
  obtain ⟨q,hq,hq',hL,hD⟩ := chern e.M (e.total t).1 (e.gram_smooth ht)
    ((e.base.open_target.eventually_mem ha).mono
      fun x hx => ⟨e.selfadjoint x hx,e.positive x hx⟩)
    (e.velocity t v).1 (e.total t).2 (e.velocity t v).2
  let a : ℝ := mfderiv ID IR r t v
  let b : ℝ := mfderiv ID IR r t ((complexJ D T).J t v)
  let y := mfderiv ID IB p t v
  let d := diagonal (complexJ B S) Ω ⟨p t,y⟩
  let k := curvature e.M (e.total t).1 (e.velocity t v).1 (e.total t).2
  have hl : ddc D r t ![v,(complexJ D T).J t v] = 4*(q-k) :=
    (e.norm_levi ht v).trans hL
  have hd : a^2+b^2 ≤ 4*r t*q := by
    have ha' : a = fderiv ℝ (radius e.M) (e.total t) (e.velocity t v) := e.norm_deriv ht v
    have hb' : b = fderiv ℝ (radius e.M) (e.total t)
        (e.velocity t ((complexJ D T).J t v)) := e.norm_deriv ht _
    rw [ha',hb',e.velocity_J ht,e.metric _ ht]
    exact hD
  have hm : diagonal (complexJ D T) (pullTwo D p Ω) ⟨t,v⟩ = d := by
    rw [diagonal_pull h.pseudo]
    rfl
  have hf : diagonal (complexJ D T) (form D p r Ω c) ⟨t,v⟩ =
      deriv φ (r t) * (4*(q-k)) + deriv (deriv φ) (r t) * (a^2+b^2) + (1+8*c)*d := by
    change ddc D (φ ∘ r) t ![v,(complexJ D T).J t v] +
      (1+8*c) * diagonal (complexJ D T) (pullTwo D p Ω) ⟨t,v⟩ = _
    rw [hm,ddc_comp (h.smooth t) (φ_smooth (h.nonneg t)),hl]
  have he := scalar (h.nonneg t) (base_nonneg g (p t) y) hc hq
    (e.curvature_le hc' ht v) hd
  rw [hf,hm,radial_deriv (h.smooth t) (ρ_smooth (h.nonneg t))]
  refine ⟨he.1,fun hv => he.2 ?_⟩
  by_cases hy : y = 0
  · right
    apply hq' _ (e.vertical_ne ht hv hy)
    rw [e.velocity_fst ht,show mfderiv ID IB p t v = 0 from hy,map_zero]
    rfl
  exact Or.inl (g.2.2 ⟨p t,y⟩ hy)

theorem kahler (g : Hermitian (complexJ B S) Ω) (hg : ClosedTwo Ω) (hc : 0 ≤ c) :
    Hermitian (complexJ D T) (form D p r Ω c) ∧ ClosedTwo (form D p r Ω c) := by
  obtain ⟨hs,hl,ht⟩ := h.form_regular g hg
  exact ⟨⟨hs,ht,fun z => (h.estimate g hc z.1 z.2).2⟩,hl⟩

end Bounded
end NonlinearBKNMorphism.Subfibrations.Calabi
