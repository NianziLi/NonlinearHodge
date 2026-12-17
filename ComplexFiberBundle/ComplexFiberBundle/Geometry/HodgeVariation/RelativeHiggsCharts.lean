import ComplexFiberBundle.Geometry.HodgeVariation.FrameClasses
import ComplexFiberBundle.Geometry.HodgeVariation.TransportInFamilyQuotients
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonTopology

noncomputable section

open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Rechart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {D : Parameter} {G Z η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]


variable {B : Type*} [TopologicalSpace B] {M : ComplexBase B}
    {X : B → Type*} [∀ b, TopologicalSpace (X b)]
    {κ μ : Type*}
    {c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ}
    {d : ∀ b, μ → OpenPartialHomeomorph (X b) ℂ}

open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

namespace Change

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Change M c d)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]

section
variable {V : B → Type*} [∀ b, TopologicalSpace (V b)]
    (A : ∀ b, Atlas (V b) E (X b) G ι) (H : Charts G Z η) (e : η)

def whole : Space F A c H e ≃ Space F A d H e :=
  Equiv.sigmaCongrRight (fun b => h.fiber F (A b) H e)

def regular : SmoothPart F A c H e ≃ SmoothPart F A d H e :=
  Equiv.sigmaCongrRight (fun b => h.goodFiber F (A b) H e)

theorem whole_hol :
    QuotientHol (families F A c H e M) (families F A d H e M) (h.whole F A H e) := by
  apply quotientHol_of_families
  intro P q hq
  exact ⟨hq.1,h.transport F hq.1 (fun t => A (q t).1) H e (fun t => (q t).2.val) hq.2⟩

theorem regular_hol (P : Parameter) (q : P.Pts → SmoothPart F A c H e)
    (hq : smoothPlots F A c H e M P q) :
    smoothPlots F A d H e M P (fun t => h.regular F A H e (q t)) :=
  (h.whole_hol F A H e).2.2 P (fun t => inclusion F A c H e (q t)) hq

end

variable {Δ : Type*} {V : Δ → B → Type*} [∀ δ b, TopologicalSpace (V δ b)]
    (J : ∀ δ b, Atlas (V δ b) E (X b) G ι) (H : Charts G Z η) (e : η)

def total : Total J c H e ≃ Total J d H e :=
  Equiv.sigmaCongrRight (fun δ => h.regular (ℂ × Z) (J δ) H e)

/-- The equivalence acts on the original holomorphic family quotient
plots and on the fixed-curve plots in both directions. -/
theorem total_iff (P : Parameter) (q : P.Pts → Total J c H e) :
    totalPlots J c H e M P q ↔
      totalPlots J d H e M P (fun t => h.total J H e (q t)) := by
  let g := fun δ => h.regular (ℂ × Z) (J δ) H e
  obtain ⟨hf,hg⟩ := sumPlots.equiv (r := fun δ => smoothPlots (ℂ × Z) (J δ) c H e M)
    (s := fun δ => smoothPlots (ℂ × Z) (J δ) d H e M)
    g (fun δ => h.regular_hol (ℂ × Z) (J δ) H e)
      (fun δ => h.symm.regular_hol (ℂ × Z) (J δ) H e)
  refine ⟨hf P q,fun ht => ?_⟩
  have hv := hg P (fun t => h.total J H e (q t)) ht
  change totalPlots J c H e M P (fun t => (h.total J H e).symm (h.total J H e (q t))) at hv
  simpa only [Equiv.symm_apply_apply] using hv

def homeomorph :
    let _ := familyTopology (totalPlots J c H e M)
    let _ := familyTopology (totalPlots J d H e M)
    Total J c H e ≃ₜ Total J d H e := by
  let _ := familyTopology (totalPlots J c H e M)
  let _ := familyTopology (totalPlots J d H e M)
  refine ⟨h.total J H e,⟨fun V hV P q hq => ?_⟩,⟨fun V hV P q hq => ?_⟩⟩
  · exact hV P _ ((h.total_iff J H e P q).mp hq)
  exact hV P _ ((h.symm.total_iff J H e P q).mp hq)

theorem relative_higgs_charts :
    let _ := familyTopology (totalPlots J c H e M)
    let _ := familyTopology (totalPlots J d H e M)
    let F := h.homeomorph J H e
    (∀ z, (F z).1 = z.1 ∧ (F z).2.1 = z.2.1) ∧
    (∀ P q, totalPlots J c H e M P q ↔
      totalPlots J d H e M P (fun t => F (q t))) ∧
    ∀ b,
      let g := Equiv.sigmaCongrRight (fun δ => h.goodFiber (ℂ × Z) (J δ b) H e)
      (∀ x, F (insert J c H e b x) = insert J d H e b (g x)) ∧
      (∀ P q, atPlots J c H e b P q → atPlots J d H e b P (fun t => g (q t))) ∧
      ∀ P q, atPlots J d H e b P q → atPlots J c H e b P (fun t => g.symm (q t)) := by
  refine ⟨fun _ => ⟨rfl,rfl⟩,h.total_iff J H e,fun b => ?_⟩
  exact ⟨fun _ => rfl,sumPlots.equiv (fun δ => h.goodFiber (ℂ × Z) (J δ b) H e)
    (fun δ => h.good_map (ℂ × Z) (J δ b) H e)
    (fun δ => h.symm.good_map (ℂ × Z) (J δ b) H e)⟩

end Change

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Rechart
end
