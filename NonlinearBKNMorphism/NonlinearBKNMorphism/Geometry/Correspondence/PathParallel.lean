import NonlinearBKNMorphism.Geometry.Correspondence.SmoothPathMoment
import NonlinearBKNMorphism.Geometry.Correspondence.MovingAction
import NonlinearBKNMorphism.Geometry.Correspondence.ImmersionLie

/-!
# Parallelism of the normalized moment in reduced frames

The connection coefficient is a Lie algebra valued one-form in a
moving frame. The scalar derivative and the Lie bracket with an
arbitrary admissible field have matching coefficients. This proves
the comoment parallel without a choice of effective action.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter VectorField
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated

namespace NonlinearBKNMorphism.Coupling.Associated.MovingAction

variable {K L Y E B : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [ChartedSpace E Y] [MulAction K Y]
    [LieGroup 𝓘(ℝ,L) ∞ K] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [ContMDiffSMul 𝓘(ℝ,L) 𝓘(ℝ,E) ∞ K Y]
    [FiniteDimensional ℝ L]

open FiberFrame Global

local notation "I₀" => 𝓘(ℝ,B × E)

variable (K) in
theorem differentiable_section
    (y : Y) {s : B} {α : B → L} (a : B) (ha : ContDiffAt ℝ ∞ α s) :
    MDifferentiableAt I₀ (I₀).tangent
      (fun z => (⟨z,field K y a α z⟩ : TangentBundle I₀ (B × E))) (s,chartAt E y y) := by
  apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
  refine _root_.Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
  let t := (s,chartAt E y y)
  have hv : ContDiffAt ℝ ∞ (field K y a α) t :=
    contDiffAt_const.prodMk (((smooth_chart K y (L := L) (E := E)).comp t contDiffAt_snd).clm_apply
      (ha.comp t contDiffAt_fst))
  simpa only [trivializationAt_model_space_apply] using! (contMDiffAt_iff_contDiffAt.mpr hv)

variable {M X : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [TopologicalSpace X]
    [ChartedSpace M X] [IsManifold 𝓘(ℝ,M) ∞ X]

local notation "I₁" => 𝓘(ℝ,M)

theorem transport (μ : HamiltonianAction K L Y E) (y : Y) {s : B} {α β : B → L}
    (a : B) (ha : ContDiffAt ℝ ∞ α s) (hb : ContDiffAt ℝ ∞ β s)
    {f : B × E → X} {U W : (x : X) → TangentSpace I₁ x}
    {p : X → ℝ}
    (hf : ContMDiffAt I₀ I₁ ∞ f (s,chartAt E y y))
    (hU : ContMDiffAt I₁ (I₁).tangent ∞
      (fun x => (⟨x,U x⟩ : TangentBundle I₁ X)) (f (s,chartAt E y y)))
    (hW : ContMDiffAt I₁ (I₁).tangent ∞
      (fun x => (⟨x,W x⟩ : TangentBundle I₁ X)) (f (s,chartAt E y y)))
    (hp : ContMDiffAt I₁ 𝓘(ℝ,ℝ) ∞ p (f (s,chartAt E y y)))
    (h₁ : ∀ᶠ z in 𝓝 (s,chartAt E y y), D (B × E) M f z (field K y a α z) = U (f z))
    (h₂ : ∀ᶠ z in 𝓝 (s,chartAt E y y), D (B × E) M f z (field K y 0 β z) = W (f z))
    (h₃ : p ∘ f =ᶠ[𝓝 (s,chartAt E y y)]
      fun z => μ.μ ((chartAt E y).symm z.2) (β z.1)) :
    let t := (s,chartAt E y y)
    let c := fderiv ℝ β s a + commutator K (α s) (β s)
    (mlieBracket I₁ U W (f t) : M) = D (B × E) M f t (0,chartField K L (chartAt E y) t.2 c) ∧
      D M ℝ p (f t) (U (f t)) = μ.μ y c := by
  let t := (s,chartAt E y y)
  have ht := mlieBracket_related (f := f) (x := t) (V' := U) (W' := W)
    (V := fun z => field K y a α z) (W := fun z => field K y 0 β z) hf
    (differentiable_section K y a ha) (differentiable_section K y 0 hb)
    (hU.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)) h₁ h₂
  have he := mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := B × E)
    (V := fun z => field K y a α z) (W := fun z => field K y 0 β z) (s := Set.univ)
  rw [lieBracketWithin_univ] at he
  have he' : (mlieBracket I₀ (fun z => field K y a α z) (fun z => field K y 0 β z) t : B × E) =
      lieBracket ℝ (field K y a α) (field K y 0 β) t := congrFun he t
  constructor
  · exact ht.symm.trans (congrArg (D (B × E) M f t)
      (he'.trans (bracket K y a (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp)))))
  · have hd := mfderiv_comp t (f := f) (hp.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,h₃.fderiv_eq] at hd
    have h := DFunLike.congr_fun hd.symm (field K y a α t)
    exact (congrArg (D M ℝ p (f t)) h₁.self_of_nhds.symm).trans
      (h.trans (parallel y μ a (hb.differentiableAt (by simp)) (α s)))

end NonlinearBKNMorphism.Coupling.Associated.MovingAction

open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Coupling NonlinearBKNMorphism.Coupling.Associated
namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u z
attribute [local instance] structureAction tensorAction realModel realTower realManifold

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K)
    (form : SuspendedMetric.Tensor L.Y)
    (H : PathCover K → L.G.Points ⧸ stabilizer L form)

local notation "G" => ReductiveGroup.Points (ReductiveOfKahlerType.G L)
local notation "K₀" => stabilizer L form
local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "X" => CoverAtlas.Space (atlas K) L
local notation "A" => B × V
local notation "bundleP" => CoverAtlas.bundle (atlas K) L (surjective K)
local notation "dev" => development K L

@[instance_reducible] private def parallelQuotient {G' : Type*} [Group G'] (K' : Subgroup G') :
    MulAction G' (G' ⧸ K') := inferInstance

local instance pathParallelAction : MulAction L.G.Points (L.G.Points ⧸ stabilizer L form) :=
  parallelQuotient _

set_option maxHeartbeats 1200000

open Filter Global FiberFrame

variable [Nonempty L.Y.carrier]

namespace FrameAt

variable {L form H} (e : ∀ t : K.S.carrier, FrameAt L form H t)

def coords (r : S) (y : Y) (z : A) : X :=
  (e ((chartAt B r).symm z.1)).eval ((chartAt V y).symm z.2)

omit [Nonempty L.Y.carrier] in
theorem center {r s : S} (hs : s ∈ (chartAt B r).source) (y : Y) :
    coords e r y (chartAt B r s,chartAt V y y) = (e s).eval y := by
  simp only [coords,(chartAt V y).left_inv (mem_chart_source _ _)]
  exact congrArg (fun t => (e t).eval y) ((chartAt B r).left_inv hs)

variable {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]

theorem coord_vertical {r : S} {y : Y} {z : A}
    (hz : z.2 ∈ (chartAt V y).target) (hf : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (coords e r y) z)
    (a : Z) :
    D A A (coords e r y) z (0,chartField K₀ Z (chartAt V y) z.2 a) =
      (((e ((chartAt B r).symm z.1)).deriv ((chartAt V y).symm z.2)
        (fundamental K₀ Z V ((chartAt V y).symm z.2) a)).val : A) := by
  let i : V → A := fun v => (z.1,v)
  let g := e ((chartAt B r).symm z.1)
  have hi := (hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id z.2)
  have hc := (contMDiffOn_chart_symm (I := 𝓘(ℝ,V)) (x := y) (n := ∞)).contMDiffAt
    ((chartAt V y).open_target.mem_nhds hz)
  have he := mfderiv_comp z.2 (f := i) (g := coords e r y) (hf.mdifferentiableAt (by simp))
    (show MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,A) i z.2 from hi.differentiableAt.mdifferentiableAt)
  have eq : coords e r y ∘ i = g.eval ∘ (chartAt V y).symm := rfl
  rw [eq,mfderiv_comp _ ((g.smooth _).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at he
  have hv : fderiv ℝ i z.2 = _ := hi.fderiv
  rw [hv] at he
  let w := fundamental K₀ Z V ((chartAt V y).symm z.2) a
  have h₁ : D V V (chartAt V y).symm z.2 (chartField K₀ Z (chartAt V y) z.2 a) = w :=
    FiberFrame.chart_inverse (chartAt V y) contMDiffOn_chart contMDiffOn_chart_symm z.2 hz w
  refine (DFunLike.congr_fun he.symm (chartField K₀ Z (chartAt V y) z.2 a)).trans ?_
  exact (congrArg (D V A g.eval ((chartAt V y).symm z.2)) h₁).trans (g.deriv_val _ _).symm

end FrameAt

namespace ReductionData

variable {L form H} {eqv : ∀ γ : K.PiOne, ∀ p : PathCover K, H (γ • p) = L.ρ γ • H p}
    {Z : Type z} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [TopologicalSpace (stabilizer L form)] [ChartedSpace Z (stabilizer L form)]
    [IsTopologicalGroup (stabilizer L form)] [CompactSpace (stabilizer L form)]
    [MeasurableSpace (stabilizer L form)] [BorelSpace (stabilizer L form)]
    [ContinuousSMul (stabilizer L form) L.Y.carrier] [FiniteDimensional ℝ Z]
    (R : ReductionData L form H eqv (Z := Z))

variable (h : SuspendedMetric.Kahler L.Y form)

    [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier]

variable (c : Chart.Cover R.associated)

local notation "H₀" => R.connection h c

/-- Local form of the principal connection in a reduced frame.
The coefficient may depend on the base point, but is the same
for all points of that fiber. -/
def PrincipalCharts : Prop :=
  ∀ (r : S) (a : B) (s : S), s ∈ (chartAt B r).source →
    ∃ (e : ∀ t : S, FrameAt L form H t) (α : B → Z),
      FrameAt.SmoothAt e s ∧ ContDiffAt ℝ ∞ α (chartAt B r s) ∧
      ∀ y : Y, ∀ᶠ z in 𝓝 (chartAt B r s,chartAt V y y),
        ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,A) ∞ (FrameAt.coords e r y) z ∧
        D A A (FrameAt.coords e r y) z (MovingAction.field K₀ y a α z) =
          horizontalAxis H₀ r a (FrameAt.coords e r y z)

omit [LieGroup 𝓘(ℝ,Z) ∞ (stabilizer L form)]
    [ContMDiffSMul 𝓘(ℝ,Z) 𝓘(ℝ,L.Y.model) ∞ (stabilizer L form) L.Y.carrier] in
theorem PrincipalCharts.smooth (hc : R.PrincipalCharts h c) :
    ∀ s : S, ∃ e : ∀ t, FrameAt L form H t, FrameAt.SmoothAt e s := by
  intro s
  obtain ⟨e,_,he,_⟩ := hc s 0 s (mem_chart_source _ _)
  exact ⟨e,he⟩

set_option maxHeartbeats 1500000

theorem parallel (hc : R.PrincipalCharts h c) : R.moment.Parallel H₀ := by
  intro r a W hW x hx
  obtain ⟨s,hs⟩ : ∃ s : S, (bundleP).f x = s := ⟨_,rfl⟩
  have hs' : s ∈ (chartAt B r).source := by rwa [← hs]
  obtain ⟨e,α,he,ha,hf⟩ := hc r a s hs'
  let p := chartAt B r s
  let k := chartAt B r
  have hk : k.symm p = s := k.left_inv hs'
  have hi : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k.symm p :=
    contMDiffOn_chart_symm.contMDiffAt (k.open_target.mem_nhds (k.map_source hs'))
  obtain ⟨b,hb,hg⟩ := R.smooth_generator h e W he hW hs'
  let β := b ∘ k.symm
  have hb' : ContDiffAt ℝ ∞ β p := by
    have he' : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,Z) ∞ b (k.symm p) := by rwa [hk]
    exact contMDiffAt_iff_contDiffAt.mp (he'.comp p hi)
  let u := fderiv ℝ β p a + commutator K₀ (α p) (β p)
  let U := horizontalAxis H₀ r a
  let T := mlieBracket 𝓘(ℝ,A) U W
  let μ := R.action.normalized R.associated.o
  have pair (y : Y) :
      (T ((e s).eval y) : A) = (((e s).deriv y (fundamental K₀ Z V y u)).val : A) ∧
      D A ℝ (R.moment.value W) ((e s).eval y) (U ((e s).eval y)) = μ.μ y u := by
    let l := chartAt V y
    let t := (p,l y)
    let f := FrameAt.coords e r y
    have hz : f t = (e s).eval y := FrameAt.center e hs' y
    have hq : (bundleP).f (f t) ∈ (chartAt B r).source := by
      rw [hz]
      change (atlas K).project L ((e s).eval y) ∈ _
      rwa [(e s).projects]
    have hu := horizontal_smooth (P := bundleP) (K := H₀) hq a
    have hp : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ (R.moment.value W) (f t) := by
      rw [hz]
      exact R.smooth_value h e W he hW hs' y
    have h₀ : ContinuousAt (fun z : A => k.symm z.1) t :=
      (show ContinuousAt k.symm t.1 from hi.continuousAt).comp (continuousAt_fst (p := t))
    have h₁ : ∀ᶠ z in 𝓝 t, ∀ v : Y, (W ((e (k.symm z.1)).eval v) : A) =
        (((e (k.symm z.1)).deriv v (fundamental K₀ Z V v (β z.1))).val : A) := by
      have hg' := h₀.eventually
        (show ∀ᶠ v in 𝓝 (k.symm p), ∀ w, (W ((e v).eval w) : A) =
          (((e v).deriv w (fundamental K₀ Z V w (b v))).val : A) by rwa [hk])
      exact hg'
    have h₂ : ∀ᶠ z in 𝓝 t, D A A f z (MovingAction.field K₀ y 0 β z) = W (f z) := by
      have hm : ∀ᶠ z in 𝓝 t, z.2 ∈ l.target :=
        (continuousAt_snd (p := t)).eventually
          (l.open_target.eventually_mem (l.map_source (mem_chart_source _ _)))
      filter_upwards [hm,h₁,hf y] with z hj h₀' hj'
      exact (FrameAt.coord_vertical e hj hj'.1 (β z.1)).trans (h₀' (l.symm z.2)).symm
    have h₃ : R.moment.value W ∘ f =ᶠ[𝓝 t]
        fun z => μ.μ (l.symm z.2) (β z.1) := by
      filter_upwards [h₁] with z h₀'
      exact R.moment_value h (e (k.symm z.1)) W h₀' (l.symm z.2)
    have ee := MovingAction.transport (U := U) (W := W) (f := f) μ y a ha hb'
      (hf y).self_of_nhds.1 hu (hW (f t) hq).1 hp ((hf y).mono fun _ h => h.2) h₂ h₃
    have ev : D A A f t (0,chartField K₀ Z l t.2 u) =
        (((e s).deriv y (fundamental K₀ Z V y u)).val : A) := by
      have eq := FrameAt.coord_vertical e (r := r) (y := y) (z := t)
        (l.map_source (mem_chart_source _ _)) (hf y).self_of_nhds.1 u
      have h₄ : (chartAt B r).symm t.1 = s := hk
      have h₅ : (chartAt V y).symm t.2 = y := l.left_inv (mem_chart_source _ _)
      rw [h₄,h₅] at eq
      exact eq
    exact ⟨(congrArg (fun z => (T z : A)) hz.symm).trans (ee.1.trans ev),
      (congrArg (fun z => D A ℝ (R.moment.value W) z (U z)) hz.symm).trans ee.2⟩
  have hm := (R.along_iff h (e s) T).mpr ⟨u,fun y => (pair y).1⟩
  have he' : ∀ y : Y, D A ℝ (R.moment.value W) ((e s).eval y) (U ((e s).eval y)) =
      R.moment.value T ((e s).eval y) := fun y =>
    (pair y).2.trans (R.moment_value h (e s) T (fun w => (pair w).1) y).symm
  obtain ⟨y,hy⟩ := (e s).equiv.surjective ⟨x,hs⟩
  have hxy : (e s).eval y = x := congrArg Subtype.val hy
  have he₀ := he' y
  rw [hxy] at he₀
  exact ⟨by rw [hs]; exact hm,he₀⟩

end ReductionData
end NonlinearBKNMorphism.Graphs.Suspension.PathCover
