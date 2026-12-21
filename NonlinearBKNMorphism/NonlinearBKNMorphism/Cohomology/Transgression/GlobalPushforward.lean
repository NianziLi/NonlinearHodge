import NonlinearBKNMorphism.Cohomology.Transgression.ChartPushforward
import NonlinearBKNMorphism.Cohomology.Transgression.FiberAtlas

/-!
# Fiber integration as a global differential form

The value is computed using one relative atlas through the given
point. Pulling the resulting field back to any of the chosen charts
recovers the smooth coefficient integrals in that chart. In particular
the choices need not vary continuously with the base point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.FiberAtlas

open MeasureTheory Set Filter Coupling.Global SubmersionAtlas
open scoped Topology ContDiff Manifold

variable {B V X S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]
    [MeasurableSpace B] [MeasurableSpace V] [BorelSpace V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [MeasurableSpace X]
    [TopologicalSpace S] [ChartedSpace B S] {k l : ℕ}
    {f : X → S} {O : Subfibrations.TwoForm (B × V) X}
    {e : Module.Basis (Fin (2*k)) ℝ V}
    (A : FiberAtlas f e O)

variable (γ : X → (B × V) [⋀^Fin (2*k+l)]→L[ℝ] ℝ)

/-- Integration over the oriented fibers of real dimension 2k. -/
def pushforward (s : S) : B [⋀^Fin l]→L[ℝ] ℝ :=
  ((A.atlas s).chartPush e O γ (A.q s s)).compContinuousLinearMap (D B B (A.q s) s)

def Regular {m : ℕ} (γ : X → (B × V) [⋀^Fin m]→L[ℝ] ℝ) :=
  ∀ s, (A.atlas s).RegularForm γ

variable {γ}

theorem pushforward_apply (hg : A.Regular γ) (s : S) (v : Fin l → B) :
    A.pushforward γ s v =
      (A.atlas s).pushForm e O γ (D B B (A.q s) s ∘ v) (A.q s s) :=
  (A.orients s).chartPush_apply _ (hg s) ((A.q s).map_source (A.mem s))

/-- The coefficient transformation rule at a point in an arbitrary chart. -/
theorem pushforward_chart (hg : A.Regular γ) (p : S) (y : B) (hy : y ∈ (A.q p).target) :
    (A.pushforward γ ((A.q p).symm y)).compContinuousLinearMap (D B B (A.q p).symm y) =
      (A.atlas p).chartPush e O γ y := by
  obtain ⟨s, hs, rfl⟩ := (A.q p).surjOn hy
  rw [(A.q p).left_inv hs]
  let c := A.q p
  let d := A.q s
  have hi := (A.inverse p).contMDiffAt (c.open_target.mem_nhds (c.map_source hs))
  have hf := (A.forward s).contMDiffAt (d.open_source.mem_nhds (A.mem s))
  have hd : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d (c.symm (c s)) := by
    rwa [c.left_inv hs]
  have ha : DifferentiableAt ℝ (d ∘ c.symm) (c s) :=
    (contMDiffAt_iff_contDiffAt.mp (hd.comp (c s) hi)).differentiableAt (by simp)
  have he : fderiv ℝ (d ∘ c.symm) (c s) =
      (D B B d s).comp (D B B c.symm (c s)) := by
    have hh := mfderiv_comp (c s) (hd.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, c.left_inv hs] at hh
    exact hh
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, A.pushforward_apply hg,
    (A.orients p).chartPush_apply _ (hg p) (c.map_source hs)]
  apply pushForm_change v hs ha (A.mem s) (A.orients s) (hg s)
  intro i
  rw [he]
  rfl

theorem pushforward_smooth (hg : A.Regular γ) (p : S) :
    ContDiffOn ℝ ∞ (fun y => (A.pushforward γ ((A.q p).symm y)).compContinuousLinearMap
      (D B B (A.q p).symm y)) (A.q p).target :=
  ((A.orients p).chartPush_smooth (hg p)).congr (A.pushforward_chart hg p)

variable (α : Subfibrations.TwoForm (B × V) X)

/-- The fiberwise volume, including the empty vertical frame for k = 0. -/
def volume (s : S) : ℝ :=
  A.pushforward (l := 0) (powerField α k) s (fun i => i.elim0)

/-- The normalized transgressed two-form. -/
def raw : Subfibrations.TwoForm B S :=
  fun s => ((k : ℝ)+1)⁻¹ • A.pushforward (l := 2) (powerField α (k+1)) s

/-- The corrected transgression from Definition 5.30. -/
def corrected (ζ : Subfibrations.TwoForm B S) : Subfibrations.TwoForm B S :=
  fun s => A.raw α s - A.volume α s • ζ s

variable {α}

theorem regular_power (hα : Subfibrations.SmoothTwo α) (m : ℕ) :
    A.Regular (powerField α m) := fun s => (A.atlas s).regular_powerField α hα m

theorem volume_chart (hα : Subfibrations.SmoothTwo α)
    (s : S) (y : B) (hy : y ∈ (A.q s).target) :
    A.volume α ((A.q s).symm y) = (A.atlas s).fiberVolume e O α y := by
  let v : Fin 0 → B := fun i => i.elim0
  have h := DFunLike.congr_fun (A.pushforward_chart (l := 0) (A.regular_power hα k) s y hy) v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    (A.orients s).chartPush_apply _ (A.regular_power hα k s) hy] at h
  rw [volume, fiberVolume_eq]
  exact (congrArg (A.pushforward (l := 0) (powerField α k) ((A.q s).symm y))
    (Subsingleton.elim _ _)).trans h

theorem raw_chart (hα : Subfibrations.SmoothTwo α)
    (s : S) (y : B) (hy : y ∈ (A.q s).target) (a b : B) :
    plot (A.raw α) (A.q s).symm y ![a,b] = (A.atlas s).fiberPair e O α a b y := by
  have h := DFunLike.congr_fun
    (A.pushforward_chart (l := 2) (A.regular_power hα (k+1)) s y hy) ![a,b]
  rw [(A.orients s).chartPush_apply _ (A.regular_power hα (k+1) s) hy] at h
  rw [fiberPair_eq, ← h, div_eq_inv_mul]
  rfl


theorem volume_apply (hα : Subfibrations.SmoothTwo α) (s : S) :
    A.volume α s = (A.atlas s).fiberVolume e O α (A.q s s) := by
  simpa only [(A.q s).left_inv (A.mem s)] using
    A.volume_chart hα s (A.q s s) ((A.q s).map_source (A.mem s))

theorem raw_apply (hα : Subfibrations.SmoothTwo α) (s : S) (a b : B) :
    val (A.raw α) s ![a,b] =
      (A.atlas s).fiberPair e O α (D B B (A.q s) s a) (D B B (A.q s) s b) (A.q s s) := by
  let L := D B B (A.q s) s
  have he : L ∘ ![a,b] = ![L a,L b] := by funext i; fin_cases i <;> rfl
  change ((k:ℝ)+1)⁻¹ * A.pushforward (l := 2) (powerField α (k+1)) s ![a,b] = _
  rw [A.pushforward_apply (A.regular_power hα (k+1)),fiberPair_eq,div_eq_inv_mul,
    show D B B (A.q s) s ∘ ![a,b] = _ from he]


omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] [MeasurableSpace B]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace X] in
theorem smooth_corrected_input (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hα : Subfibrations.SmoothTwo α) {ζ : Subfibrations.TwoForm B S}
    (hζ : Subfibrations.SmoothTwo ζ) :
    Subfibrations.SmoothTwo (α - Subfibrations.pullTwo (B × V) f ζ) := by
  intro n p U ho hp
  exact (hα p U ho hp).sub ((hζ.pull hf) p U ho hp)

/-- Definition 5.30. The single pushforward of the corrected power
equals the raw transgression minus the volume multiple of the correction. -/
theorem raw_sub_pull (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hα : Subfibrations.SmoothTwo α) {ζ : Subfibrations.TwoForm B S}
    (hζ : Subfibrations.SmoothTwo ζ) :
    A.raw (α - Subfibrations.pullTwo (B × V) f ζ) = A.corrected α ζ := by
  funext s
  apply two_ext (A := B)
  intro a b
  let L := D B B (A.q s) s
  have h (x : B) : D B B (A.q s).symm (A.q s s) (L x) = x :=
    MetricTensor.chartInverse_forward (A.q s) (A.forward s) (A.inverse s) s (A.mem s) x
  have he : plot ζ (A.q s).symm (A.q s s) ![L a,L b] = val ζ s ![a,b] := by
    have hw : D B B (A.q s).symm (A.q s s) ∘ ![L a,L b] = ![a,b] := by
      funext i
      fin_cases i
      · exact h a
      · exact h b
    change val ζ ((A.q s).symm (A.q s s))
      (D B B (A.q s).symm (A.q s s) ∘ ![L a,L b]) = _
    rw [hw,(A.q s).left_inv (A.mem s)]
  change val (A.raw (α - Subfibrations.pullTwo (B × V) f ζ)) s ![a,b] = val (A.raw α) s ![a,b] - A.volume α s * val ζ s ![a,b]
  rw [A.raw_apply (smooth_corrected_input hf hα hζ), A.raw_apply hα, A.volume_apply hα,
    (A.orients s).fiberPair_sub_pull ζ hf (A.inverse s) hα _ _
      ((A.q s).map_source (A.mem s)), ← he]

end NonlinearBKNMorphism.Bochner.FiberAtlas

