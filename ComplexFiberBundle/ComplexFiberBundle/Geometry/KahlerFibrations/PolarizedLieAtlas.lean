import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedCoordinateLaws
import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedMotions

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y] {ι : Type*} {L : LineAtlas n Y ι}

local notation "Z" => Coord n


open LieCoordinates

variable [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]

/-- The full subgroup of liftable automorphisms, with its compact-open
topology, is a complex Lie group. Evaluation on the model is jointly
holomorphic on the whole group. -/
theorem polarizedLieAtlas (L : LineAtlas n Y ι) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ (d : ℕ) (c : ChartedSpace (Fin d → ℂ) (polarizedGroup L)),
      letI := c
      LieGroup 𝓘(ℂ,Fin d → ℂ) ⊤ (polarizedGroup L) ∧
      MDifferentiable ((𝓘(ℂ,Fin d → ℂ)).prod 𝓘(ℂ,Z)) 𝓘(ℂ,Z)
        (fun q : polarizedGroup L × Y => q.1.val.e q.2) := by
  let := actionTopology (evalGroup (polarizedGroup L))
  let := (actionTopology_spec.{_,0} L).1
  obtain ⟨d,x,l,W,hsep,hW,hs⟩ := liftableSamples L
  obtain ⟨F,h₀,hF,hv⟩ := polarizedMotions L W hW
  have reg : RegularMotion F := hF.mono fun _ h y => (h y).1
  have inv : RegularMotion (fun p => (F p)⁻¹) := hF.mono fun _ h y => (h y).2
  have hd (v : Fin d → ℂ) (i) :
      l i (fderiv ℂ (fun p => chartAt Z (x i) ((F p).val.e (x i))) 0 v) = v i := by
    rw [hv]
    exact hs v i
  obtain ⟨e,r,he,he₀,ef,es,hr⟩ := LieCoordinates.chart x l h₀ reg hd hsep
  obtain ⟨hm,hi,hc⟩ := laws x ef hr h₀ reg inv es
  obtain ⟨c,hG,_,hb,hz⟩ := localComplexLieAtlas e he he₀ hm hi hc
  let := c
  let := hG
  exact ⟨d,c,hG,evaluation inv (fun g p => (hb g p).trans
    (congrArg (fun a => g * a) (es p))) hz⟩

/-- The finite-dimensional Lie presentation needed for the cscK
construction exists for any holomorphic line bundle on a compact
complex manifold. The equivalence remembers the original topology and
the tautological action. -/
theorem polarizedGroupPresentation (L : LineAtlas n Y ι) :
    letI := actionTopology (evalGroup (polarizedGroup L))
    ∃ (G : ComplexManifold.{0}) (_ : Group G.carrier)
      (_ : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier)
      (A : PolarizedAction L (complexFrame G))
      (e : G.carrier ≃* polarizedGroup L),
        IsHomeomorph e ∧ ∀ g, A.act g = (e g).val := by
  let := actionTopology (evalGroup (polarizedGroup L))
  let := (actionTopology_spec.{_,0} L).2.1
  let := (actionTopology_spec.{_,0} L).2.2.1
  obtain ⟨d,c,hG,h⟩ := polarizedLieAtlas L
  let := c
  let := hG
  let G : ComplexManifold.{0} := { carrier := polarizedGroup L, model := Fin d → ℂ }
  let : Group G.carrier := inferInstanceAs (Group (polarizedGroup L))
  let : LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier := hG
  let e : G.carrier ≃* polarizedGroup L := MulEquiv.refl _
  exact ⟨G,inferInstance,inferInstance,polarizedActionOfEvaluation (G := G) e h,e,
    (Homeomorph.refl _).isHomeomorph,fun _ => rfl⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
