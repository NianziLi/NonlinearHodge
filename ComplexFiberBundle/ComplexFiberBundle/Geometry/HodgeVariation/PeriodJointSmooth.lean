import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexRegularity
import ComplexFiberBundle.Geometry.HodgeVariation.PeriodFrameComparison

noncomputable section
open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "R" => (Fin k → ℝ)
local notation "H" => (R × R)
local notation "C" => Coordinates R
local notation "L" => FamilyEnd k


open scoped ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {π : E → MarkedPeriodMatrix k} {x : E} {Y : E → (FamilyEnd k)ˣ}
    (Q : ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ)

def realMatrix (π : E → MarkedPeriodMatrix k) (s : E) := (periodMatrixParts (π s)).1

variable [FiniteDimensional ℂ E]
variable (hπ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ π y)
    (hy : ∀ᶠ y in 𝓝 x, (Y y).val = (periodMatrixParts (π y)).2)

private theorem after {U V W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : U → V} {g : V → W} {p : U} {q : V}
    (hg : ContDiffAt ℝ ∞ g q) (hf : ContDiffAt ℝ ∞ f p) (e : f p = q) :
    ContDiffAt ℝ ∞ (g ∘ f) p := by
  subst q
  exact hg.comp p hf

include hπ hy

theorem smooth_parts :
    ContDiffAt ℝ ∞ (realMatrix π) x ∧
    ContDiffAt ℝ ∞ (fun y => (Y y).val) x ∧
    ContDiffAt ℝ ∞ (fun y => ((Y y)⁻¹).val) x := by
  have p := contDiffAt_of_eventually_differentiableAt hπ
  have q := periodMatrixParts.contDiff.contDiffAt.comp x p
  have dy : ContDiffAt ℝ ∞ (fun y => (Y y).val) x :=
    (contDiffAt_snd.comp x q).congr_of_eventuallyEq hy
  have di := (contDiffAt_ringInverse ℝ (Y x) (n := ∞)).comp x dy
  exact ⟨contDiffAt_fst.comp x q,dy,by simpa only [Function.comp_def,Ring.inverse_unit] using di⟩

theorem smooth_A (v : C) :
    ContDiffAt ℝ ∞ (fun a : E × C => A (Y a.1) a.2) (x,v) := by
  obtain ⟨_,dy,di⟩ := smooth_parts hπ hy
  have fst : ContDiffAt ℝ ∞ (Prod.fst : E × C → E) (x,v) := contDiffAt_fst
  have snd : ContDiffAt ℝ ∞ (Prod.snd : E × C → C) (x,v) := contDiffAt_snd
  have y := dy.comp _ fst
  have j := di.comp _ fst
  have p := contDiffAt_snd.comp _ snd
  have q := contDiffAt_fst.comp _ snd
  exact ((y.clm_apply (contDiffAt_snd.comp _ p)).prodMk
    (y.clm_apply (contDiffAt_fst.comp _ p))).prodMk
    ((j.clm_apply (contDiffAt_snd.comp _ q)).neg.prodMk
      (j.clm_apply (contDiffAt_fst.comp _ q)).neg)

theorem smooth_beta (v : C) :
    ContDiffAt ℝ ∞ (fun a : E × C => beta (Y a.1) a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => (beta (Y a.1)).symm a.2) (x,v) := by
  have fst : ContDiffAt ℝ ∞ (Prod.fst : E × C → E) (x,v) := contDiffAt_fst
  have snd : ContDiffAt ℝ ∞ (Prod.snd : E × C → C) (x,v) := contDiffAt_snd
  have hb : ContDiffAt ℝ ∞ (fun a : E × C => (a.1,B a.2)) (x,v) :=
    fst.prodMk (B.toContinuousLinearMap.contDiff.contDiffAt.comp _ snd)
  have hk := after (smooth_A hπ hy (B v)) hb rfl
  exact ⟨(snd.add hk).const_smul ((Real.sqrt 2)⁻¹),(snd.sub hk).const_smul ((Real.sqrt 2)⁻¹)⟩

theorem smooth_J (w : H) :
    ContDiffAt ℝ ∞ (fun a : E × H => J (realMatrix π a.1) (Y a.1) a.2) (x,w) := by
  obtain ⟨ds,dy,di⟩ := smooth_parts hπ hy
  have fst : ContDiffAt ℝ ∞ (Prod.fst : E × H → E) (x,w) := contDiffAt_fst
  have snd : ContDiffAt ℝ ∞ (Prod.snd : E × H → H) (x,w) := contDiffAt_snd
  have s := ds.comp _ fst
  have y := dy.comp _ fst
  have j := di.comp _ fst
  have p := contDiffAt_fst.comp _ snd
  have q := contDiffAt_snd.comp _ snd
  have h := j.clm_apply (q.add (s.clm_apply p))
  exact h.prodMk ((y.clm_apply p).add (s.clm_apply h)).neg

theorem smooth_coordinates (v : C) :
    ContDiffAt ℝ ∞ (fun a : E × C => logCoord (realMatrix π a.1) (Y a.1) a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => (logCoord (realMatrix π a.1) (Y a.1)).symm a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C =>
      horizontalCoordinates (periodMatrixParts (π a.1)).1 (periodMatrixParts (π a.1)).2 a.2)
        (x,v) := by
  have p := smooth_parts hπ hy
  obtain ⟨d,d'⟩ := familyPeriod_smoothAt (realMatrix π) Y (x,v) p.1 p.2.1
  refine ⟨contDiffAt_snd.comp _ d,contDiffAt_snd.comp _ d',?_⟩
  refine (contDiffAt_snd.comp _ d').congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hy] with a ha
  change (Y a.1).val = _ at ha
  rw [horizontalCoordinates,← ha,Ring.inverse_unit]
  rfl

theorem smooth_hodge (u w : H) :
    ContDiffAt ℝ ∞ (fun a : E × H × H =>
      hodge (realMatrix π a.1) (Y a.1) Q a.2.1 a.2.2) (x,u,w) := by
  have fst : ContDiffAt ℝ ∞ (Prod.fst : E × H × H → E) (x,u,w) := contDiffAt_fst
  have snd : ContDiffAt ℝ ∞ (Prod.snd : E × H × H → H × H) (x,u,w) := contDiffAt_snd
  have d := after (smooth_J hπ hy u) (fst.prodMk (contDiffAt_fst.comp _ snd)) rfl
  exact (Q.contDiff.contDiffAt.comp _ d).clm_apply (contDiffAt_snd.comp _ snd)

theorem smooth_metric (v w : C) :
    ContDiffAt ℝ ∞ (fun a : E × C × C =>
      metric (periodMatrixParts (π a.1)).1 (Y a.1) Q a.2.1 a.2.2) (x,v,w) := by
  have fst : ContDiffAt ℝ ∞ (Prod.fst : E × C × C → E) (x,v,w) := contDiffAt_fst
  have snd : ContDiffAt ℝ ∞ (Prod.snd : E × C × C → C × C) (x,v,w) := contDiffAt_snd
  have dv := after (smooth_coordinates hπ hy v).1 (fst.prodMk (contDiffAt_fst.comp _ snd)) rfl
  have dw := after (smooth_coordinates hπ hy w).1 (fst.prodMk (contDiffAt_snd.comp _ snd)) rfl
  let p := logCoord (realMatrix π x) (Y x)
  have term (l : C →L[ℝ] H) := after (smooth_hodge Q hπ hy (l (p v)) (l (p w)))
    (fst.prodMk ((l.contDiff.contDiffAt.comp _ dv).prodMk (l.contDiff.contDiffAt.comp _ dw))) rfl
  exact (term re).add (term im)

theorem smooth_potential (v : C) :
    ContDiffAt ℝ ∞ (fun a : E × C => potential π Q a.1 a.2) (x,v) := by
  have fst : ContDiffAt ℝ ∞ (Prod.fst : E × C → E) (x,v) := contDiffAt_fst
  have snd : ContDiffAt ℝ ∞ (Prod.snd : E × C → C) (x,v) := contDiffAt_snd
  have d := im.contDiff.contDiffAt.comp _ snd
  refine (after (smooth_hodge Q hπ hy (im v) (im v))
    (fst.prodMk (d.prodMk d)) rfl).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually hy] with a ha
  exact potential_eq π a.1 Q (Y a.1) ha.symm a.2

/-- Joint regularity in base and fiber variables in an arbitrary
real marking. The twist and inverse are smooth maps of total spaces. -/
theorem smooth_period_twist (v w : C) :
    ContDiffAt ℝ ∞ (fun a : E × C => A (Y a.1) a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => beta (Y a.1) a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => (beta (Y a.1)).symm a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C × C =>
      metric (periodMatrixParts (π a.1)).1 (Y a.1) Q a.2.1 a.2.2) (x,v,w) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => potential π Q a.1 a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => logCoord (realMatrix π a.1) (Y a.1) a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C => (logCoord (realMatrix π a.1) (Y a.1)).symm a.2) (x,v) ∧
    ContDiffAt ℝ ∞ (fun a : E × C =>
      horizontalCoordinates (periodMatrixParts (π a.1)).1 (periodMatrixParts (π a.1)).2 a.2)
        (x,v) :=
  ⟨smooth_A hπ hy v,(smooth_beta hπ hy v).1,(smooth_beta hπ hy v).2,
    smooth_metric Q hπ hy v w,smooth_potential Q hπ hy v,smooth_coordinates hπ hy v⟩


end NonlinearHodge.PaperGeometry.PeriodCoordinates.Polarized
