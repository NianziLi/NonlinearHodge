import ComplexFiberBundle.Geometry.KahlerFibrations.UnitaryAtlasMetric

namespace NzLean.RelativelyKahlerFibrations.Definition44

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AdaptedFrames
open NzLean.RelativelyKahlerFibrations.Lemma43
open TopologicalSpace
open scoped Manifold ContDiff

universe u v

/-- The complex manifolds used for the base and model fiber have the
finite-dimensional complex atlas and separation properties supplied
by `PaperGeometry.HolomorphicMonodromy`. -/
theorem complexManifoldData (M : ComplexManifold.{u}) :
    FiniteDimensional ℂ M.model ∧
    IsManifold 𝓘(ℂ, M.model) ⊤ M.carrier ∧
    T2Space M.carrier ∧ SecondCountableTopology M.carrier :=
  ⟨M.finiteModel, M.smoothAtlas, M.hausdorff, M.countableBasis⟩

variable (S : ComplexManifold.{u}) (E : Type*) (V : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X : Type u} [TopologicalSpace X] [ChartedSpace E X]
    (f : X → S.carrier)

/-- The imported fiber is the level set of f with the topology induced
by its inclusion into the given total space. -/
theorem fiberData (s : S.carrier) :
    Atlas.Fiber f s = {x : X // f x = s} ∧
    (inferInstance : TopologicalSpace (Atlas.Fiber f s)) =
      TopologicalSpace.induced (fun x : Atlas.Fiber f s => x.val)
        (inferInstance : TopologicalSpace X) :=
  ⟨rfl, rfl⟩

variable [fiberCharts : ∀ s : S.carrier, ChartedSpace V (Atlas.Fiber f s)]
    (wX : (s : S.carrier) → PairField V (Atlas.Fiber f s))
    (Y : ComplexManifold.{v}) (wY : PairField Y.model Y.carrier)

/-- Li–Sheng, arXiv:2602.13838v3, §4, Fiberwise Kähler metrics,
Definition 4.4, source line 1521.

The map f, its fiber complex structures, the vertical form ωX/S and
the model (Y, ωY) are fixed before the atlas is chosen. The underlying
real model of S is used for the smooth product trivializations.
`IsotrivialAtlas` requires biholomorphic fiber identifications, and
`UnitaryFor` requires their transitions to preserve ωY.

Lemma 4.3 constructs a unique fiberwise Kähler metric for such an
atlas. Equality with that metric expresses that the atlas is unitary
for the specified ωX/S. The equivalence below expands this equality
into the pullback and smoothness conditions. -/
def IsModeledOn : Prop :=
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  ∃ (hY : KahlerInCharts Y wY) (ι : Type u)
    (A : IsotrivialAtlas E S.model V f Y ι) (hu : UnitaryFor A wY),
    wX = Classical.choose (existsUniqueFiberwiseKahler A wY hY hu).exists

/-- The atlas induces precisely the prescribed pullbacks. In inverse
fiber frames these are Kähler forms, and in product coordinates their
bilinear coefficients depend smoothly on both the base and fiber
coordinates. The last two conditions unfold `FiberwiseKahler` from
Lemma 4.3. -/
theorem isModeledOn_iff :
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    IsModeledOn S E V f wX Y wY ↔
      KahlerInCharts Y wY ∧
      ∃ (ι : Type u) (A : IsotrivialAtlas E S.model V f Y ι),
        UnitaryFor A wY ∧
        (∀ (i : ι) (s : S.carrier) (hs : s ∈ A.U i),
          wX s = pairPull V Y.model (A.frame i s hs) wY) ∧
        (∀ (i : ι) (s : S.carrier) (hs : s ∈ A.U i),
          KahlerInCharts Y (pairPull Y.model V (A.frame i s hs).symm (wX s))) ∧
        ∀ (i : ι) (a : S.carrier) (b : Y.carrier),
          ∃ c : S.model × Y.model → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ),
            ∀ (s : S.carrier) (hs : s ∈ A.U i),
              s ∈ (chartAt S.model a).source →
              ∀ z : Y.model, z ∈ (chartAt Y.model b).target →
                ContDiffAt ℝ ∞ c ((chartAt S.model a) s, z) ∧
                ∀ r t : Y.model,
                  pairPull Y.model Y.model (chartAt Y.model b).symm
                    (pairPull Y.model V (A.frame i s hs).symm (wX s)) z r t =
                      c ((chartAt S.model a) s, z) r t := by
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  constructor
  · intro h
    obtain ⟨hY, ι, A, hu, heq⟩ := h
    refine ⟨hY, ι, A, hu, ?_⟩
    rw [heq]
    have hw := Classical.choose_spec (existsUniqueFiberwiseKahler A wY hY hu).exists
    exact ⟨hw.2, hw.1⟩
  · intro h
    obtain ⟨hY, ι, A, hu, hpull, hlocal⟩ := h
    have hk : FiberwiseKahler A wX := hlocal
    have huniq := existsUniqueFiberwiseKahler A wY hY hu
    refine ⟨hY, ι, A, hu, ?_⟩
    exact huniq.unique ⟨hk, hpull⟩ (Classical.choose_spec huniq.exists)

/-- An atlas indexed in any universe suffices. Choosing a chart through
each base point gives an atlas indexed by S. The pullback equations
identify ωX/S with the metric constructed by Lemma 4.3 on this cover,
so no separate smoothness or atlas size hypothesis is needed. -/
theorem IsModeledOn.of_unitaryAtlas {ι : Type*} (hY : KahlerInCharts Y wY)
    (ha :
      letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
      ∃ A : IsotrivialAtlas E S.model V f Y ι,
        UnitaryFor A wY ∧
        ∀ (i : ι) (s : S.carrier) (hs : s ∈ A.U i),
          wX s = pairPull V Y.model (A.frame i s hs) wY) :
    IsModeledOn S E V f wX Y wY := by
  letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  obtain ⟨A, hu, hpull⟩ := ha
  let idx : S.carrier → ι := fun s => Classical.choose (A.cover s)
  let D : IsotrivialAtlas E S.model V f Y S.carrier :=
    { total_manifold := A.total_manifold
      base_manifold := A.base_manifold
      fiber_manifold := A.fiber_manifold
      U := fun i => A.U (idx i)
      open_U := fun i => A.open_U (idx i)
      cover := fun s => ⟨s, Classical.choose_spec (A.cover s)⟩
      chart := fun i => A.chart (idx i)
      source_eq := fun i => A.source_eq (idx i)
      target_eq := fun i => A.target_eq (idx i)
      chart_smooth := fun i => A.chart_smooth (idx i)
      inverse_smooth := fun i => A.inverse_smooth (idx i)
      frame := fun i => A.frame (idx i)
      frame_eq := fun i => A.frame_eq (idx i)
      hol := fun i => A.hol (idx i)
      invHol := fun i => A.invHol (idx i) }
  have hunit : UnitaryFor D wY := fun i j => hu (idx i) (idx j)
  have hp : ∀ (i s : S.carrier) (hs : s ∈ D.U i),
      wX s = pairPull V Y.model (D.frame i s hs) wY :=
    fun i => hpull (idx i)
  have hw := Classical.choose_spec (existsUniqueFiberwiseKahler D wY hY hunit).exists
  refine ⟨hY, S.carrier, D, hunit, ?_⟩
  funext s
  obtain ⟨i, hs⟩ := D.cover s
  exact (hp i s hs).trans (hw.2 i s hs).symm

/- Definition 4.4 supplies the metric predicate. The parent Theorem
1.16 (= 6.32) still requires the geometry of arbitrary curve families,
the actual moduli spaces and the nonabelian Hodge comparison. -/

end NzLean.RelativelyKahlerFibrations.Definition44