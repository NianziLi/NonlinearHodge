import ComplexFiberBundle.Geometry.HodgeVariation.ClassifyingType
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedRelativeHiggs

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
open Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G Z κ η Δ E ι α B : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : Δ → Type*} [∀ i, TopologicalSpace (V i)]


/-- Jointly continuous curve coordinates in the marked product.
Only smoothness on the individual slices is used here. -/
structure SurfaceCharts (D : Charts S (Fin 2 → ℝ) κ)
    (c : B → α → OpenPartialHomeomorph S ℂ) : Prop where
  cover : ∀ b x, ∃ i, x ∈ (c b i).source
  op : ∀ i, IsOpen {p : S × B | p.1 ∈ (c p.2 i).source}
  cont : ∀ i (p : S × B), p.1 ∈ (c p.2 i).source →
    ContinuousAt (fun q : S × B => c q.2 i q.1) p
  smooth : ∀ b i j x, x ∈ (c b i).source → x ∈ (D.c j).source →
    ContDiffAt ℝ ∞ ((c b i) ∘ (D.c j).symm) (D.c j x)

theorem SurfaceCharts.marking {c : B → α → OpenPartialHomeomorph S ℂ}
    (h : SurfaceCharts D c) {P : Parameter} {b : P.Pts → B} (hb : Continuous b) :
    Marking P D (fun t => c (b t)) := by
  let k := fun p : S × P.Pts => (p.1,b p.2)
  have hk : Continuous k := continuous_fst.prodMk (hb.comp continuous_snd)
  exact ⟨fun t => h.cover (b t),fun i => (h.op i).preimage hk,
    fun i p hp => (h.cont i (k p) hp).comp (f := k) hk.continuousAt,fun t => h.smooth (b t)⟩

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : ∀ d, Atlas (V d) E S G ι)
    (c : B → α → OpenPartialHomeomorph S ℂ)
    (H : Charts G Z η) (e : η) (N : ComplexBase B)

abbrev AllClasses := Σ d, Space F (fun _ : B => A d) c H e
abbrev RegularClasses := Σ d, SmoothPart F (fun _ : B => A d) c H e

/-- Families on the union of all listed models. The projection to the
label set has no prescribed regularity, even at a single point. -/
def across : Plots (AllClasses F A c H e) := fun P q =>
  N.plots P (fun t => (q t).2.1) ∧
    represents (D := P) (X := fun _ => S) F (fun t => A (q t).1)
      (fun t => c (q t).2.1) H e (fun t => (q t).2.2.val)

theorem across_stable : ParamStable (across F A c H e N) := by
  intro P Q q k hq hk
  exact ⟨N.stable P Q _ k hq.1 hk,represents_precomp (D := P) (X := fun _ => S)
    F (fun t => A (q t).1) (fun t => c (q t).2.1)
    H e (fun t => (q t).2.2.val) hq.2 k hk⟩

theorem across_const : Descent.Constants (across F A c H e N) := by
  intro P q
  exact ⟨N.const P q.2.1,fixed_const F (A q.1) (c q.2.1) H e P q.2.2⟩

theorem across_one (d : Δ) :
    inducedPlots (across F A c H e N) (Sigma.mk d) =
      families F (fun _ : B => A d) c H e N := rfl

def regularInclusion : RegularClasses F A c H e → AllClasses F A c H e :=
  Sigma.map id (fun d => inclusion F (fun _ : B => A d) c H e)

variable [CompleteSpace F] [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
    [T2Space S] [CompactSpace S]

/-- Separated representatives force the index to be locally constant.
The classification theorem is applied to the unrestricted family. -/
theorem across_component_open (hg : ComplexSemisimple H e)
    (h : ∀ d, Principal (A d) D H) (hc : SurfaceCharts D c)
    (hs : ∀ i j, SmoothIsom (A i) (A j) → i = j) (d : Δ) :
    PlotOpen (across F A c H e N) {z | z.1 = d} := by
  intro P q hq
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ho := label_locally_constant hg (fun t : P.Pts => h (q t).1)
    (hc.marking hq.1.1) hq.2 x
  filter_upwards [ho] with t ht
  exact (hs _ _ ((Model.label_iff_isom hg _ _).1 ht)).trans hx

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
