import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonTopology
import ComplexFiberBundle.Geometry.HodgeVariation.TransportInFamilyQuotients
import ComplexFiberBundle.Geometry.HodgeVariation.InducedSumPlots

noncomputable section

open Set Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.OpenRestriction

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

section Topology
variable {Y W : Type*} {r : Plots Y} {s : Plots W} {V : Set Y}

/-- The induced plot topology on a plot-open subset is exactly the
subspace topology. A plot of the ambient space need not land entirely
in V, so restrict its analytic parameter locus before using the test. -/
theorem open_image (hr : ParamStable r) (ho : PlotOpen r V) {T : Set ↥V}
    (hT : PlotOpen (inducedPlots r Subtype.val) T) :
    PlotOpen r (Subtype.val '' T) := by
  intro P q hq
  let S := q ⁻¹' V
  have hS : IsOpen S := ho P q hq
  let D := paramPart P S hS
  let j := pin P S hS
  have hj : ParamHol D P j := by
    constructor
    · have hc : Continuous (fun t : D.Pts => t.val) := continuous_subtype_val
      exact hc.subtype_mk (fun t => (j t).property)
    · exact fun _ => ⟨id,Eventually.of_forall (fun _ => differentiableAt_id),
        Eventually.of_forall fun _ => rfl⟩
  have hm (z : D.Pts) : q (j z) ∈ V := by
    obtain ⟨t,ht,he⟩ := z.property
    have h : j z = t := Subtype.ext he.symm
    rw [h]
    exact ht
  let a : D.Pts → ↥V := fun z => ⟨q (j z), hm z⟩
  let i : ↥S → D.Pts := fun t => ⟨t.val.val,t.val,t.property,rfl⟩
  have hi : Continuous i :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun t => (i t).property)
  have h := (hT D a (hr P D q j hq hj)).preimage hi
  have eq : q ⁻¹' (Subtype.val '' T) = Subtype.val '' (i ⁻¹' (a ⁻¹' T)) := by
    ext x
    constructor
    · rintro ⟨t,ht,he⟩
      have hx : x ∈ S := show q x ∈ V by rw [← he]; exact t.property
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      change a (i ⟨x,hx⟩) ∈ T
      rw [show a (i ⟨x,hx⟩) = t from Subtype.ext he.symm]
      exact ht
    · rintro ⟨x,hx,rfl⟩
      exact ⟨a (i x),hx,rfl⟩
  rw [eq]
  exact hS.isOpenMap_subtype_val _ h

def of_plots (e : W ≃ ↥V) (hr : ParamStable r) (ho : PlotOpen r V)
    (h : ∀ P (q : P.Pts → W), s P q ↔ r P (fun t => (e (q t)).val)) :
    letI := familyTopology r
    letI := familyTopology s
    W ≃ₜ ↥V := by
  letI := familyTopology r
  letI := familyTopology s
  refine ⟨e,?_,?_⟩
  · have hc : Continuous (fun w => (e w).val) :=
      ⟨fun _ hi P q hq => hi P _ ((h P q).mp hq)⟩
    exact hc.subtype_mk (fun w => (e w).property)
  · refine ⟨fun T hT => isOpen_induced_iff.mpr ?_⟩
    have ht : PlotOpen (inducedPlots r Subtype.val) (e.symm ⁻¹' T) := by
      intro P q hq
      apply hT P (fun t => e.symm (q t))
      rw [h]
      simpa only [Equiv.apply_symm_apply,inducedPlots] using hq
    exact ⟨_,open_image hr ho ht,Set.preimage_image_eq _ Subtype.val_injective⟩
end Topology

variable {G E Z ι κ η : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {B Δ : Type*} [TopologicalSpace B]
  {X : B → Type*} [∀ b, TopologicalSpace (X b)]
  {V : Δ → B → Type*} [∀ d b, TopologicalSpace (V d b)]
  (J : ∀ d b, Atlas (V d b) E (X b) G ι)
  (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ)
  (K : Charts G Z η) (k : η)

omit [TopologicalSpace B] in
def equiv (U : Set B) :
    Total (fun d (u : ↥U) => J d u.val) (fun u => c u.val) K k ≃
      {z : Total J c K k // z.2.1 ∈ U} where
  toFun z := ⟨⟨z.1,z.2.1.val,z.2.2⟩,z.2.1.property⟩
  invFun z := ⟨z.val.1,⟨z.val.2.1,z.property⟩,z.val.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {U : Set B} {M : ComplexBase ↥U} {N : ComplexBase B}

local notation "JU" => (fun d (u : Subtype (fun b => b ∈ U)) => J d (Subtype.val u))
local notation "cU" => (fun (u : Subtype (fun b => b ∈ U)) => c (Subtype.val u))
local notation "F" => (ℂ × Z)
local notation "rp" => (totalPlots J c K k N)
local notation "sp" => (totalPlots JU cU K k M)

private theorem stable (d : Δ) :
    ParamStable (smoothPlots F (J d) c K k N) := by
  intro P Q b i hb hi
  exact Descent.stable (families F (J d) c K k N) P Q
    (fun t => inclusion F (J d) c K k (b t)) i hb hi

theorem isOpen_over (N : ComplexBase B) (hU : IsOpen U) :
    PlotOpen (totalPlots J c K k N) {z | z.2.1 ∈ U} := by
  apply (sumPlots.open_iff (stable J c K k (N := N)) _).mpr
  intro d P q hq
  have ho : PlotOpen (families F (J d) c K k N) {z | z.1 ∈ U} :=
    fun _ _ h => hU.preimage h.1.1
  exact saturated_preimage_open ho
    (q := fun t => inclusion F (J d) c K k (q t)) hq

variable (hU : IsOpen U)
  (hM : ∀ P (p : P.Pts → ↥U), M.plots P p ↔ N.plots P (fun t => (p t).val))

include hU hM in
private theorem branch_plots (d : Δ) :
    smoothPlots F (JU d) cU K k M = inducedPlots (smoothPlots F (J d) c K k N)
      (fun z : SmoothPart F (JU d) cU K k => ⟨z.1.val,z.2⟩) := by
  let i : Space F (JU d) cU K k → Space F (J d) c K k := fun z => ⟨z.1.val,z.2⟩
  let W : Set (Space F (J d) c K k) := {z | z.1 ∈ U}
  let j : ↥W → Space F (JU d) cU K k := fun z => ⟨⟨z.val.1,z.property⟩,z.val.2⟩
  let r := families F (J d) c K k N
  let s := families F (JU d) cU K k M
  have ho : PlotOpen r W := fun _ _ h => hU.preimage h.1.1
  have forward : QuotientHol s r i := by
    apply quotientHol_of_families
    intro P q h
    exact ⟨(hM P (fun t => (q t).1)).mp h.1,h.2⟩
  have backward : QuotientHol (inducedPlots r Subtype.val) s j := by
    apply quotientHol_of_families
    intro P q h
    exact ⟨(hM P (fun t => (j (q t)).1)).mpr h.1,h.2⟩
  funext P q
  apply propext
  let a := fun t => inclusion F (JU d) cU K k (q t)
  change Saturated s P a ↔ Saturated r P (fun t => i (a t))
  refine ⟨forward.2.2 P a,?_⟩
  intro hr
  have hm : ∀ t, i (a t) ∈ W := fun t => (a t).1.property
  exact backward.2.2 P (fun t => ⟨i (a t),hm t⟩)
    (Saturated.restrict (families_stable F (J d) c K k N) ho hr hm)

include hU hM in
theorem plots_iff (P : Parameter) (q : P.Pts → Total JU cU K k) :
    sp P q ↔ rp P (fun t => (equiv J c K k U (q t)).val) := by
  let i := fun d (z : SmoothPart F (JU d) cU K k) =>
    (⟨z.1.val,z.2⟩ : SmoothPart F (J d) c K k)
  have h : sp = inducedPlots rp (Sigma.map id i) := by
    unfold totalPlots
    rw [sumPlots_induced]
    exact congrArg sumPlots (funext (branch_plots J c K k hU hM))
  rw [h]
  rfl

/-- On an open base, taking all regular fiber loci of the analytic
quotients gives the original family topology restricted to that open. -/
def homeomorph (hU : IsOpen U)
    (hM : ∀ P (p : P.Pts → ↥U), M.plots P p ↔ N.plots P (fun t => (p t).val)) :
    letI := familyTopology rp
    letI := familyTopology sp
    Total JU cU K k ≃ₜ {z : Total J c K k // z.2.1 ∈ U} :=
  of_plots (r := rp) (s := sp) (V := {z : Total J c K k | z.2.1 ∈ U})
    (equiv J c K k U) (sumPlots.stable (stable J c K k (N := N)))
    (isOpen_over J c K k N hU) (plots_iff J c K k hU hM)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.OpenRestriction
end
