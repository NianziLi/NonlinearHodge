import ComplexFiberBundle.Geometry.PeriodMaps.LocallySplitDirectImage

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Submersion

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open MovingData LocalSheaf

section Curves
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace (Coord 1) A] [ChartedSpace (Coord 1) B]
    {u : B → A} (hu : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,Coord 1) ⊤ u)

/-- Pull back an actual structure-sheaf class by precomposing both slots. -/
def pullHolOne : HolOne 1 A →ₗ[ℂ] HolOne 1 B where
  toFun := restrictOne hu (U := ⊤) (fun _ => trivial)
  map_add' x y := by
    induction x using cls_induction (oxCoeff (Coord 1) A); rename_i p
    induction y using cls_induction (oxCoeff (Coord 1) A); rename_i q
    rw [← cls_add]
    exact cls_add _ (restrictCode hu (U := ⊤) (fun _ => trivial) p)
      (restrictCode hu (U := ⊤) (fun _ => trivial) q)
  map_smul' a x := by
    induction x using cls_induction (oxCoeff (Coord 1) A); rename_i p
    rw [← cls_smul]
    exact cls_smul _ a (restrictCode hu (U := ⊤) (fun _ => trivial) p)

theorem pullHolOne_cls (p : Code (oxCoeff (Coord 1) A) ⊤) :
    pullHolOne hu (cls _ p) = cls _ (restrictCode hu (U := ⊤) (fun _ => trivial) p) := rfl

theorem pullHolOne_inverse {v : A → B}
    (hv : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,Coord 1) ⊤ v) (h : ∀ x, u (v x) = x)
    (x : HolOne 1 A) : pullHolOne hv (pullHolOne hu x) = x := by
  induction x using cls_induction (oxCoeff (Coord 1) A); rename_i p
  rw [pullHolOne_cls, pullHolOne_cls]
  apply cls_ext
  intro i j
  change p.rep (u (v i)) (u (v j)) = p.rep i j
  rw [h,h]

end Curves

variable {X Y S T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace T]

/-- Universal property of the commuting analytic square, tested against
finite dimensional complex manifolds. Both factorization and uniqueness
are required in the holomorphic category. -/
def AnalyticCartesian (F D Z : Type)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    (f : X → S) (h : Y → T) (e : Y → X) (g : T → S) : Prop :=
  ∀ (M L : Type) [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]
    [TopologicalSpace L] [T2Space L] [ChartedSpace M L] [IsManifold 𝓘(ℂ,M) 1 L]
    (a : L → X) (b : L → T), ContMDiff 𝓘(ℂ,M) 𝓘(ℂ,D) ⊤ a →
    ContMDiff 𝓘(ℂ,M) 𝓘(ℂ,F) ⊤ b → (∀ x, f (a x) = g (b x)) →
      ∃! c : L → Y, ContMDiff 𝓘(ℂ,M) 𝓘(ℂ,Z) ⊤ c ∧
        (∀ x, e (c x) = a x) ∧ ∀ x, h (c x) = b x

variable {E F D Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    {f : X → S} {h : Y → T} {e : Y → X} {g : T → S}
variable {U : CoverDolbeault.OpenCover X X} {V : CoverDolbeault.OpenCover Y Y}
    (k : AdaptedFrames.Atlas (E := D) (B := E) f U (Coord 1))
    (hk : k.InverseHolomorphic)
    (l : AdaptedFrames.Atlas (E := Z) (B := F) h V (Coord 1))
    (hl : l.InverseHolomorphic)

include hk in
/-- A map of curves into a fiber is holomorphic if its ambient map is.
The adapted vertical coordinate is the second projection of the total chart. -/
theorem holomorphicIntoFiber {A : Type} [TopologicalSpace A] [ChartedSpace (Coord 1) A]
    [IsManifold 𝓘(ℂ,Coord 1) 1 A] {s : S} (u : A → CurveFiber f s)
    (hu : ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,D) ⊤ (fun a => (u a).val)) :
    letI : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
    ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,Coord 1) ⊤ u := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f s) := k.fiberChartedSpace s
  let _ : IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f s) :=
    k.fiber_isManifold_of_inverseHolomorphic s hk
  let _ : IsManifold 𝓘(ℂ,Coord 1) 1 (CurveFiber f s) :=
    IsManifold.of_le (n := ∞) (by simp)
  apply inclusion_analytic
  intro a
  let i := Classical.choose (k.fiberChart_cover s (u a))
  have hi : (u a).val ∈ U.U i := (Classical.choose_spec (k.fiberChart_cover s (u a))).1
  have h₁ := (k.total_derivative i ⟨(u a).val,hi⟩).mdifferentiableAt
  have h₂ := (h₁.comp a ((hu a).mdifferentiableAt (by simp))).snd
  refine (mdifferentiableAt_iff _ _).mpr ⟨?_,?_⟩
  · exact (tendsto_subtype_rng (p := fun x : X => f x = s) (f := u)
      (x := u a) (l := 𝓝 a)).mpr (hu a).continuousAt
  · exact ((mdifferentiableAt_iff _ _).mp h₂).2

variable (q : PullSquare f h e g)

/-- The actual restriction of the given map of total spaces. -/
def fiberMap (t : T) (y : CurveFiber h t) : CurveFiber f (g t) :=
  ⟨e y.val,(q.comm _).trans (congrArg g y.property)⟩

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ Z]
    [IsManifold 𝓘(ℂ,D) 1 X] [IsManifold 𝓘(ℂ,Z) 1 Y]
    (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 X] in
include hk hl he in
theorem fiberMap_analytic (t : T) :
    letI : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
    letI : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
    ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,Coord 1) ⊤ (fiberMap q t) := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
  let _ : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
  let _ : IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber h t) :=
    l.fiber_isManifold_of_inverseHolomorphic t hl
  let _ : IsManifold 𝓘(ℂ,Coord 1) 1 (CurveFiber h t) :=
    IsManifold.of_le (n := ∞) (by simp)
  exact holomorphicIntoFiber k hk (fiberMap q t) (he.comp (incl l hl t))

variable [T2Space X] [T2Space Y] (hc : AnalyticCartesian F D Z f h e g)

include hk hl he hc in
/-- Existence on the original fiber and uniqueness on the new fiber
produce a holomorphic inverse to the restricted total-space map. -/
theorem fiberMap_inverse (t : T) :
    letI : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
    letI : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
    ∃ v : CurveFiber f (g t) → CurveFiber h t,
      ContMDiff 𝓘(ℂ,Coord 1) 𝓘(ℂ,Coord 1) ⊤ v ∧
      Function.RightInverse v (fiberMap q t) ∧ Function.LeftInverse v (fiberMap q t) := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
  let _ : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
  let _ : IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber f (g t)) :=
    k.fiber_isManifold_of_inverseHolomorphic (g t) hk
  let _ : IsManifold 𝓘(ℂ,Coord 1) 1 (CurveFiber f (g t)) :=
    IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold 𝓘(ℂ,Coord 1) ∞ (CurveFiber h t) :=
    l.fiber_isManifold_of_inverseHolomorphic t hl
  let _ : IsManifold 𝓘(ℂ,Coord 1) 1 (CurveFiber h t) :=
    IsManifold.of_le (n := ∞) (by simp)
  let a : CurveFiber f (g t) → X := fun z => z.val
  obtain ⟨c,⟨hca,hce,hch⟩,_⟩ := hc (Coord 1) (CurveFiber f (g t))
    a (fun _ => t) (incl k hk (g t)) contMDiff_const (fun z => z.property)
  let v : CurveFiber f (g t) → CurveFiber h t := fun z => ⟨c z,hch z⟩
  have hu := fiberMap_analytic k hk l hl q he t
  refine ⟨v,holomorphicIntoFiber l hl v hca,fun z => Subtype.ext (hce z),?_⟩
  have huniq := hc (Coord 1) (CurveFiber h t) (a ∘ fiberMap q t) (fun _ => t)
    ((incl k hk (g t)).comp hu) contMDiff_const (fun z => (fiberMap q t z).property)
  have eq : c ∘ fiberMap q t = (fun z : CurveFiber h t => z.val) :=
    huniq.unique ⟨hca.comp hu,fun z => hce _,fun z => hch _⟩
      ⟨incl l hl t,fun _ => rfl,fun z => z.property⟩
  exact fun z => Subtype.ext (congrFun eq z)

/-- The canonical isomorphism on first cohomology of the two actual fibers. -/
def fiberPullEquiv (t : T) :
    letI : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
    letI : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
    HolOne 1 (CurveFiber f (g t)) ≃ₗ[ℂ] HolOne 1 (CurveFiber h t) := by
  let _ : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
  let _ : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
  let hu := fiberMap_analytic k hk l hl q he t
  refine LinearEquiv.ofBijective (pullHolOne hu) ?_
  obtain ⟨v,hv,hr,hl'⟩ := fiberMap_inverse k hk l hl q he hc t
  exact ⟨Function.LeftInverse.injective (pullHolOne_inverse hu hv hr),
    Function.RightInverse.surjective (pullHolOne_inverse hv hu hl')⟩

theorem fiberPullEquiv_apply (t : T) :
    letI : ChartedSpace (Coord 1) (CurveFiber f (g t)) := k.fiberChartedSpace (g t)
    letI : ChartedSpace (Coord 1) (CurveFiber h t) := l.fiberChartedSpace t
    ∀ x, fiberPullEquiv k hk l hl q he hc t x =
      pullHolOne (fiberMap_analytic k hk l hl q he t) x := fun _ => rfl

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
