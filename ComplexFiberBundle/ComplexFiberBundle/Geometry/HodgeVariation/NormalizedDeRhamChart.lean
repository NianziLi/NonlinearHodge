import ComplexFiberBundle.Geometry.HodgeVariation.DifferentialModuli
import ComplexFiberBundle.Geometry.HodgeVariation.CurveMarkings

noncomputable section

open Set Filter Metric
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {f : X → S} {P : Parameter} {b : P.Pts → S}

open DifferentialModuli

/-- The local de Rham chart at the start of the proof of Lemma 6.31.
Points here are actual isomorphism classes of differential principal
connections. Their classifying families are defined by restriction of
such connections to fibers. The smooth locus is the union of the
coordinate charts of the analytic geometric quotient. Holomorphy in
both directions is stated in those charts, using arbitrary reduced
analytic parameters so that the induced analytic structure on the
distinguished fiber is also tested. -/
theorem normalizedDeRhamChart (f : X → S) (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    [T2Space G] [ConnectedSpace G] (L : ComplexLieChart e) (hsemi : SemisimpleGroup G)
    (s : S) :
    let C := curveCoordinates A
    let R := SmoothPart L C
    let π : R → S := fun z => z.val.1
    let Rₛ := {y : R // π y = s}
    let part := fun U : Set S => {z : R // π z ∈ U}
    let hol := ChartPlot (Classifying L C)
    ∃ U : Set S, IsOpen U ∧ ∃ hs : s ∈ U,
      ∃ B : part U ≃ (↥U × Rₛ),
        ((∀ (P : Parameter) (q : P.Pts → part U),
          hol P (fun t => (q t).val.val) →
            BasePlot A P (fun t => (B (q t)).1.val) ∧
            hol P (fun t => (B (q t)).2.val.val)) ∧
          ∀ (P : Parameter) (b : P.Pts → ↥U) (q : P.Pts → Rₛ),
            BasePlot A P (fun t => (b t).val) →
            hol P (fun t => (q t).val.val) →
            hol P (fun t => (B.symm (b t,q t)).val.val)) ∧
        (∀ z : part U, (B z).1.val = π z.val) ∧
        ∀ y : Rₛ, B ⟨y.val,by rw [y.property]; exact hs⟩ = (⟨s,hs⟩,y) := by
  intro C R π Rₛ part hol
  let M := LieCharts.ofComplex e L
  obtain ⟨U,hU,hs,B,hB,hπ,hfix⟩ := normalizedInFrames f A genus M hsemi s
  let r : part U ≃ LocalPart M A U :=
    (smoothEquiv L C).subtypeEquiv (fun _ => Iff.rfl)
  let j : Rₛ ≃ ActualFiber M A s :=
    (smoothEquiv L C).subtypeEquiv (fun _ => Iff.rfl)
  let T := (r.trans B).trans (Equiv.prodCongr (Equiv.refl ↥U) j.symm)
  refine ⟨U,hU,hs,T,⟨?_,?_⟩,fun z => hπ (r z),?_⟩
  · intro P q hq
    have h := hB.1 P (fun t => r (q t))
      (smoothEquiv_hol L C P (fun t => (q t).val) hq)
    exact ⟨h.1,smoothEquiv_inv_hol L C P (fun t => (B (r (q t))).2.val) h.2⟩
  · intro P b q hb hq
    have h := hB.2 P b (fun t => j (q t)) hb
      (smoothEquiv_hol L C P (fun t => (q t).val) hq)
    exact smoothEquiv_inv_hol L C P (fun t => (B.symm (b t,j (q t))).val) h
  · intro y
    change ((B (fiberIn M A hs (j y))).1,j.symm (B (fiberIn M A hs (j y))).2) = _
    rw [hfix,j.symm_apply_apply]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
