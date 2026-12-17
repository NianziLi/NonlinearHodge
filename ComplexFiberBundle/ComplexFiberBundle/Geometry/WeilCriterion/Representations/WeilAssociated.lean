import ComplexFiberBundle.Geometry.WeilCriterion.WeilSlopeAtlas
import ComplexFiberBundle.Geometry.WeilCriterion.WeilNumerical
import ComplexFiberBundle.Geometry.WeilCriterion.Representations.WeilFieldEvaluation

/-! # Associated-bundle connection matrices and the tangent sequence -/

noncomputable section
open TopologicalSpace
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.Weil
open CoverDolbeault AdaptedFrames

universe u
variable {X S E B V ι κ G W : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [Group G] [Module (MonoidAlgebra ℂ G) W]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)
  {O : κ → Opens S} {g : κ → κ → S → G}
  {baseChange : κ → κ → S → B →L[ℂ] B} {shift : κ → κ → S → B → W}

/-- Each total-space chart refines a base trivialization. Evaluating a
fiber vector field at a point gives its vertical tangent coordinate.
The last two identities specify the base and vertical derivatives of the
fiber transition map separately. -/
structure ActionCharts (O : κ → Opens S) (g : κ → κ → S → G)
    (baseChange : κ → κ → S → B →L[ℂ] B) (shift : κ → κ → S → B → W) where
  baseIndex : ι → κ
  over : ∀ i (x : U.U i), f x.val ∈ O (baseIndex i)
  eval : ι → X → W →L[ℂ] V
  evalHol : ∀ i (x : U.U i), MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,W →L[ℂ] V) (eval i) x.val
  baseBlock : ∀ i j x (hi : x ∈ U.U i) (hj : x ∈ U.U j) v,
    k.baseD j ⟨x,hj⟩ ((k.baseD i ⟨x,hi⟩).symm v) =
      baseChange (baseIndex i) (baseIndex j) (f x) v
  basePartial : ∀ i j x (hi : x ∈ U.U i) (hj : x ∈ U.U j) v,
    (k.totalD j ⟨x,hj⟩ ((k.totalD i ⟨x,hi⟩).symm (v,0))).2 =
      eval j x (shift (baseIndex i) (baseIndex j) (f x) v)
  fiberPartial : ∀ i j x (hi : x ∈ U.U i) (hj : x ∈ U.U j) w,
    (k.totalD j ⟨x,hj⟩ ((k.totalD i ⟨x,hi⟩).symm (0,eval i x w))).2 =
      eval j x (MonoidAlgebra.of ℂ G (g (baseIndex i) (baseIndex j) (f x)) • w)

variable {k}
namespace ActionCharts
variable (C : ActionCharts k O g baseChange shift)

/-- Evaluated holomorphic connection forms satisfy the actual derivative
change law in every pair of intersecting total-space charts. -/
def slopes (a : ConnectionForms O g baseChange shift) : k.SlopeAtlas where
  slope i x := (C.eval i x.val).comp (a.coeff (C.baseIndex i) (f x.val))
  hol i x := by
    let b := C.baseIndex i
    have hA := (a.hol b (f x.val) (C.over i x)).mdifferentiableAt ((O b).isOpen.mem_nhds (C.over i x))
    have hp := hA.comp x.val (k.holomorphic x.val)
    have hcompose : DifferentiableAt ℂ
        (fun z : (W →L[ℂ] V) × (B →L[ℂ] W) => z.1.comp z.2)
        (C.eval i x.val, a.coeff b (f x.val)) :=
      differentiableAt_fst.clm_comp differentiableAt_snd
    have pair := (mdifferentiableAt_prod_module_iff (fun y => (C.eval i y, a.coeff b (f y)))).2
      ⟨C.evalHol i x,hp⟩
    exact ⟨fun y => (C.eval i y).comp (a.coeff b (f y)),
      (mdifferentiableAt_iff_differentiableAt.mpr hcompose).comp x.val pair, U.U i, x.property,
      le_rfl, fun _ => rfl⟩
  overlap i j x hi hj v := by
    let b := C.baseIndex i
    let d := C.baseIndex j
    let w := a.coeff b (f x) v
    change C.eval j x (a.coeff d (f x) (k.baseD j ⟨x,hj⟩ ((k.baseD i ⟨x,hi⟩).symm v))) =
      (k.totalD j ⟨x,hj⟩ ((k.totalD i ⟨x,hi⟩).symm (v, C.eval i x w))).2
    rw [C.baseBlock, a.overlap b d (f x) (C.over i ⟨x,hi⟩) (C.over j ⟨x,hj⟩), map_add]
    have split : (v, C.eval i x w) = (v,0) + (0,C.eval i x w) := by simp
    rw [split, map_add, map_add, Prod.snd_add, C.basePartial, C.fiberPartial, add_comm]

/-- The global horizontal lift in the tangent fibers of the given map f. -/
def globalLift (a : ConnectionForms O g baseChange shift) : k.HolomorphicLift :=
  k.liftFromSlopes (C.slopes a)

theorem globalLift_slopes (a : ConnectionForms O g baseChange shift) :
    k.slopesFromLift (C.globalLift a) = C.slopes a :=
  k.slopeEquivHolomorphicLift.left_inv _

include C in
theorem hasGlobalSplitting_of_forms (a : ConnectionForms O g baseChange shift) :
    k.holomorphicSequence.HasGlobalSplitting :=
  (k.hasGlobalSplitting_iff_slopes).mpr ⟨C.slopes a⟩

end ActionCharts
end NonlinearHodge.PaperGeometry.Weil
