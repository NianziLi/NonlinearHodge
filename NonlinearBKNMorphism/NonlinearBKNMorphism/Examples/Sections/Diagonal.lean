module
public import NonlinearBKNMorphism.Analysis.ChernLu.Gauge
import all NonlinearBKNMorphism.Analysis.ChernLu.Gauge
import all NonlinearBKNMorphism.Analysis.ChernLu.Bochner
import all NonlinearBKNMorphism.Analysis.ChernLu.Chart
import all NonlinearBKNMorphism.Analysis.ChernLu.Relative
import all NonlinearBKNMorphism.Analysis.Schwarz.Relative

/-!
# The diagonal section of a flat product over the complex line

The fibre map is the identity, with nonzero differential. This checks
the frame and Cauchy–Riemann hypotheses of Lemma 3.16 simultaneously.
-/
public noncomputable section

open Complex Filter
open scoped Topology

namespace NonlinearBKNMorphism.ChernLu.Frame

variable {E V M ι T : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype ι] [TopologicalSpace M] [ChartedSpace E M]
    {B : M → Module.Basis ι ℂ E} {v : M → ι → V} {p : M}
    {s : Frame B v p T} {φ : E → V} {Γ : ι → E × V → V}

/-- The conclusion of Corollary 3.15 in the original coordinates,
on an arbitrary basis of the source tangent space. -/
theorem Gauge.horizontal_iff (g : Gauge s φ Γ) :
    (∀ i, v p i = 0) ↔
    ∀ i, fderiv ℂ φ (chartAt E p p) (B p i) = Γ i (chartAt E p p, φ (chartAt E p p)) := by
  let x := chartAt E p p
  have hzero : (∀ i, v p i = 0) ↔ s.a x = 0 := by
    constructor
    · intro h
      ext j
      exact (s.columns j).trans (h j)
    · intro h i
      rw [← s.columns i]
      change s.a x i = _
      rw [h]
      rfl
  have hJ := g.invertible.self_of_nhds.1
  rw [hzero, g.identify.self_of_nhds, ← map_zero (g.J x), hJ.eq_iff]
  constructor
  · intro h i
    apply sub_eq_zero.mp
    exact congrArg (fun z : Columns ι V => z i) h
  · intro h
    ext j
    exact sub_eq_zero.mpr (h j)

/-- In the flat chart, −2i times the pullback of ω_X is the Gram form
of the differential of the fibre map. -/
def pullbackMetric (t : Frame B v p V) (r w : E) : ℂ :=
  inner ℂ (fderiv ℂ t.u (chartAt E p p) w) (fderiv ℂ t.u (chartAt E p p) r)

/-- Semipositivity and trace in Lemma 3.16, in the ω = (i/2)h convention. -/
theorem pullback_trace (t : Frame B v p V) (h : t.FlatChart) :
    (∀ r, 0 ≤ (t.pullbackMetric r r).re) ∧
    (∑ i, (t.pullbackMetric (B p i) (B p i)).re) = Schwarz.energy v p := by
  have hsq (z : V) : (inner ℂ z z).re = ‖z‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  constructor
  · intro r
    rw [pullbackMetric, hsq]
    exact sq_nonneg _
  · simp only [pullbackMetric, h.2, hsq, Schwarz.energy]

end NonlinearBKNMorphism.ChernLu.Frame

namespace NonlinearBKNMorphism.ChernLu.Diagonal

def basis (_ : ℂ) := Module.Basis.singleton Unit ℂ
def columns (_ : ℂ) (_ : Unit) : ℂ := 1

def frame (p : ℂ) : Frame basis columns p ℂ where
  u := id
  G := 0
  a := fun _ => WithLp.toLp 2 (fun _ : Unit => (1 : ℂ))
  P := 0
  Q := 0
  C := 0
  D := 0
  hu := contDiffAt_id
  hG := differentiableAt_const _
  columns := by intro j; rfl
  localNorm := Eventually.of_forall fun x => by
    simp [Schwarz.energy, columns, PiLp.norm_sq_eq_of_L2]
  hP := fun _ => differentiableAt_const _
  hQ := fun _ => differentiableAt_const _
  hC := fun _ => differentiableAt_const _
  hD := fun _ => differentiableAt_const _
  PD := by intros; rfl
  QC := by intros; rfl
  colX := fun _ => Eventually.of_forall fun _ _ _ => rfl
  colY := fun _ => Eventually.of_forall fun _ _ _ => rfl

theorem flat_chart (p : ℂ) : (frame p).FlatChart := by
  refine ⟨differentiableAt_id, fun i => ?_⟩
  simp [frame, basis, columns]

local instance : InnerProductSpace ℝ (Columns Unit ℂ) :=
  InnerProductSpace.rclikeToReal ℂ (Columns Unit ℂ)

def gauge (p : ℂ) : Frame.Gauge (frame p) (frame p).u (fun _ => 0) where
  J := fun _ => ContinuousLinearMap.id ℝ _
  invertible := Eventually.of_forall fun _ => Function.bijective_id
  hol := contDiffAt_id
  smooth := contDiffAt_const
  deriv := Eventually.of_forall fun _ _ => differentiableAt_const _
  identify := Eventually.of_forall fun x => by
    ext j
    simp [frame, basis, chartColumns, partialSection]
  unitaryX := by
    intro i
    refine ⟨((frame p).hP i).add ((frame p).hC i), ?_, Eventually.of_forall fun _ _ _ => ?_⟩ <;>
      simp [frame]
  unitaryY := by
    intro i
    refine ⟨((frame p).hQ i).add ((frame p).hD i), ?_, Eventually.of_forall fun _ _ _ => ?_⟩ <;>
      simp [frame]
  change := fun i => Eventually.of_forall fun x => by
    refine ⟨differentiableAt_const _, fun _ => rfl, fun b => ?_⟩
    simp [frame]

theorem chern_lu_nonzero :
    (∀ p, Schwarz.energy columns p = 1) ∧
    Schwarz.ChernLu basis columns (fun p => (frame p).grad)
      (fun p => (frame p).base) (fun p => (frame p).bisectional) :=
  ⟨fun p => by simp [Schwarz.energy, columns],
   Frame.chern_lu frame (fun p => Frame.flat_gauge_holomorphic _ (gauge p)) flat_chart⟩

end NonlinearBKNMorphism.ChernLu.Diagonal
