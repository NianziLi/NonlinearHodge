import ComplexFiberBundle.Geometry.HodgeVariation.AutomorphicCover

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ComplexConjugate
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NonlinearHodge.PaperGeometry.Suspension
namespace ComplexFiberBundle.Geometry.PeriodMaps.Automorphic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

namespace DeckCover

variable {Y C Γ : Type} [TopologicalSpace Y] [TopologicalSpace C]
  [Group Γ] [MulAction Γ C] [LocallyPathConnectedSpace Y] [SimplyConnectedSpace C]
  (P : DeckCover Y C Γ)

private theorem realized (z : TopOne Y) :
    ∃ a : Code (complexCoeff Y) ⊤, cls _ a = z ∧ ∃ F, P.Primitive a F := by
  obtain ⟨a,h⟩ := exists_code _ z
  exact ⟨a,h,P.primitive_exists a⟩

private def raw (z : TopOne Y) (g : Γ) : ℂ :=
  let F := (P.realized z).choose_spec.2.choose
  let x := Classical.arbitrary C
  F (g • x) - F x

private theorem raw_eq {a : Code (complexCoeff Y) ⊤} {F : C → ℂ}
    (h : P.Primitive a F) (g : Γ) (x : C) :
    P.raw (cls _ a) g = F (g • x) - F x := by
  have h' := (P.realized (cls _ a)).choose_spec
  exact (h'.2.choose_spec.compare h h'.1 g (Classical.arbitrary C)).trans
    (h.deck_eq g _ x)

/-- The linear period map obtained from deck increments of primitives. -/
def period : TopOne Y →ₗ[ℂ] (Γ → ℂ) where
  toFun := P.raw
  map_add' z w := by
    obtain ⟨a,rfl,F,hF⟩ := P.realized z
    obtain ⟨b,rfl,G,hG⟩ := P.realized w
    have h : P.Primitive (sumCode _ a b) (F+G) := by
      intro x
      filter_upwards [hF x,hG x] with y hy hy'
      simp only [sumCode,Pi.add_apply]
      linear_combination hy + hy'
    funext g
    let x := Classical.arbitrary C
    rw [← cls_add,Pi.add_apply,P.raw_eq h g x,P.raw_eq hF g x,P.raw_eq hG g x]
    simp only [Pi.add_apply]
    abel
  map_smul' c z := by
    obtain ⟨a,rfl,F,hF⟩ := P.realized z
    have h : P.Primitive (scaleCode _ c a) (c • F) := by
      intro x
      filter_upwards [hF x] with y hy
      simp only [scaleCode,Pi.smul_apply,← smul_sub,hy]
    funext g
    let x := Classical.arbitrary C
    rw [← cls_smul,Pi.smul_apply,P.raw_eq h g x,P.raw_eq hF g x]
    simp only [Pi.smul_apply,← smul_sub,RingHom.id_apply]

theorem period_eq {a : Code (complexCoeff Y) ⊤} {F : C → ℂ}
    (h : P.Primitive a F) (g : Γ) (x : C) :
    P.period (cls _ a) g = F (g • x) - F x := P.raw_eq h g x

theorem period_mul (z : TopOne Y) (g h : Γ) :
    P.period z (g * h) = P.period z g + P.period z h := by
  obtain ⟨a,rfl,F,hF⟩ := P.realized z
  let x := Classical.arbitrary C
  rw [P.period_eq hF (g * h) x,P.period_eq hF g (h • x),P.period_eq hF h x,mul_smul]
  abel

theorem period_conj (z : TopOne Y) (g : Γ) :
    P.period (conjugation Y z) g = conj (P.period z g) := by
  obtain ⟨a,rfl,F,hF⟩ := P.realized z
  let b := (conjugate Y).mapCode a
  have h : P.Primitive b (fun x => conj (F x)) := by
    intro x
    filter_upwards [hF x] with y hy
    exact (map_sub (starRingEnd ℂ) _ _).symm.trans
      ((congrArg (starRingEnd ℂ) hy).trans (map_sub (starRingEnd ℂ) _ _))
  let x := Classical.arbitrary C
  change P.period (cls _ b) g = _
  rw [P.period_eq h g x,P.period_eq hF g x,map_sub]

theorem period_injective [PathConnectedSpace Y] : Function.Injective P.period := by
  apply (injective_iff_map_eq_zero P.period).mpr
  intro z h
  obtain ⟨a,rfl,F,hF⟩ := P.realized z
  have surj := surjective_of_pointedCover P.cover
  choose s hs using surj
  let b := F ∘ s
  have he (x : C) : b (P.p x) = F x := by
    obtain ⟨g,hg,_⟩ := P.fiber x (s (P.p x)) (hs _).symm
    have eq := P.period_eq hF g x
    rw [h,hg] at eq
    exact sub_eq_zero.mp eq.symm
  rw [← cls_zero (complexCoeff Y)]
  symm
  refine (eq_classes _ _).mpr ⟨b,fun y _ => ?_⟩
  change a.rep y - 0 - b ∈ complexCoeff Y y
  rw [sub_zero]
  obtain ⟨x,rfl⟩ := surjective_of_pointedCover P.cover y
  refine ⟨a.rep (P.p x) (P.p x) - F x,?_⟩
  filter_upwards [P.cover.isOpenMap.image_mem_nhds (hF x)] with w hw
  obtain ⟨u,hu,rfl⟩ := hw
  simp only [Pi.sub_apply,he]
  change F u - F x = a.rep (P.p x) (P.p u) - a.rep (P.p x) (P.p x) at hu
  linear_combination -hu

theorem potential (a : Code (complexCoeff Y) ⊤) :
    ∃ F : C → ℂ, (∀ (g : Γ) x, F (g • x) = F x + P.period (cls _ a) g) ∧
      (∀ x, ∀ᶠ y in 𝓝 x, F y - F x = a.rep (P.p x) (P.p y) - a.rep (P.p x) (P.p x)) := by
  obtain ⟨F,hF⟩ := P.primitive_exists a
  refine ⟨F,fun g x => ?_,hF⟩
  rw [P.period_eq hF g x]
  abel

/-- The same primitive works for all local representatives of the class. -/
theorem potential_on {ι : Type*} (a : Code (complexCoeff Y) ⊤) (O : ι → Opens Y)
    (f : ι → Y → ℂ) (h : ∀ i x, x ∈ O i → a.rep x - f i ∈ complexCoeff Y x) :
    ∃ F : C → ℂ, (∀ (g : Γ) x, F (g • x) = F x + P.period (cls _ a) g) ∧
      ∀ i x, P.p x ∈ O i → ∀ᶠ y in 𝓝 x, F y - F x = f i (P.p y) - f i (P.p x) := by
  obtain ⟨F,hF,hG⟩ := P.potential a
  refine ⟨F,hF,fun i x hx => ?_⟩
  obtain ⟨r,hr⟩ := h i _ hx
  filter_upwards [hG x,P.cover.continuous.continuousAt.eventually hr] with y hy hy'
  have e := hy'.trans hr.self_of_nhds.symm
  simp only [Pi.sub_apply] at e
  linear_combination hy + e

/-- Naturality under any continuous map with an equivariant lift, in
particular under a change of marking by a homeomorphism. -/
theorem period_pull {Z D Λ : Type} [TopologicalSpace Z] [TopologicalSpace D]
    [Group Λ] [MulAction Λ D] [LocallyPathConnectedSpace Z] [SimplyConnectedSpace D]
    (Q : DeckCover Z D Λ) (f : Y → Z) (hf : Continuous f)
    (e : C → D) (he : Continuous e) (hproj : ∀ x, Q.p (e x) = f (P.p x))
    (φ : Γ → Λ) (hφ : ∀ (g : Γ) x, e (g • x) = φ g • e x) (z : TopOne Z) (g : Γ) :
    P.period (pull f hf z) g = Q.period z (φ g) := by
  obtain ⟨a,rfl,F,hF⟩ := Q.realized z
  have h : P.Primitive (pullCode f hf a) (F ∘ e) := by
    intro x
    filter_upwards [he.continuousAt.eventually (hF (e x))] with y hy
    simpa only [pullCode,Function.comp_apply,hproj] using hy
  let x := Classical.arbitrary C
  change P.period (cls _ (pullCode f hf a)) g = _
  rw [P.period_eq h g x,Q.period_eq hF _ (e x),Function.comp_apply,Function.comp_apply,hφ]

end DeckCover

end ComplexFiberBundle.Geometry.PeriodMaps.Automorphic
