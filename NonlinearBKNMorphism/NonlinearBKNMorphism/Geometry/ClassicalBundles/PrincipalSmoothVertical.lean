import NonlinearBKNMorphism.Geometry.ClassicalBundles.AdPseudoCover
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The smooth fundamental fields on a principal bundle

The differential of the right action evaluated on zero in the first
factor and the given Lie algebra vector in the second is smooth jointly.
This supplies the map to the tangent bundle underlying the vertical
trivialization used in the comparisons.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

open Bundle

attribute [local instance] baseReal

def fundamentalMap (x : P × G.model) : TangentBundle J P :=
  ⟨x.1,(fundamentalEquiv D x.1 x.2).val⟩

private theorem inclusion_smooth :
    ContMDiff K (ModelWithCorners.prod K K) ∞
      (fun v : G.model => (⟨1,v⟩ : TangentBundle K G.carrier)) := by
  intro v
  refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_const,?_⟩
  let e := (chartAt G.model (1 : G.carrier)).extend K
  let M := fderivWithin ℝ (e ∘ e.symm) (Set.range K) (e 1)
  exact M.contDiff.contDiffAt.contMDiffAt

local notation "R" => ModelWithCorners.prod J K
local notation "T" => ModelWithCorners.prod J J
local notation "U" => ModelWithCorners.prod K K

set_option maxHeartbeats 1200000 in
theorem fundamentalMap_smooth :
    let _ := D.smoothTotal
    ContMDiff R T ∞ (fundamentalMap D) := by
  let _ := D.smoothTotal
  dsimp only
  let f : P × G.model → TangentBundle J P × TangentBundle K G.carrier :=
    fun x => (⟨x.1,0⟩,⟨1,x.2⟩)
  have h₁ : ContMDiff R (ModelWithCorners.prod T U) ∞ f :=
    (contMDiff_zeroSection ℝ (TangentSpace J : P → Type u)).prodMap (inclusion_smooth (G := G))
  let g := (equivTangentBundleProd J P K G.carrier).symm
  have h₂ : ContMDiff (ModelWithCorners.prod T U)
      (ModelWithCorners.prod R 𝓘(ℝ,E × G.model)) ∞ g :=
    contMDiff_equivTangentBundleProd_symm
  let act := fun x : P × G.carrier => D.right x.1 x.2
  have h₃ : ContMDiff (ModelWithCorners.prod R 𝓘(ℝ,E × G.model)) T ∞ (tangentMap R J act) :=
    D.smoothRight.contMDiff_tangentMap (by simp)
  suffices h : fundamentalMap D = (tangentMap R J act) ∘ g ∘ f by
    rw [h]
    exact h₃.comp (h₂.comp h₁)
  funext x
  have ha : MDifferentiableAt R J act (x.1,1) :=
    D.smoothRight.mdifferentiable (by simp) _
  have hv : mfderiv R J act (x.1,1) (0,x.2) = orbitD D x.1 x.2 := by
    refine (mfderiv_prod_eq_add_apply (v := (0,x.2)) ha).trans ?_
    exact (congrArg (fun b : E => b + orbitD D x.1 x.2)
      (mfderiv J J (fun p => D.right p 1) x.1).map_zero).trans (zero_add _)
  have he (p q : P) (v : E) (hp : p = q) :
      (⟨p,v⟩ : TangentBundle J P) = ⟨q,v⟩ := by subst q; rfl
  exact (he x.1 (D.right x.1 1) _ (D.right_one x.1).symm).trans
    (congrArg (fun v : E => (⟨D.right x.1 1,v⟩ : TangentBundle J P)) hv.symm)

def readOmega (Ω : PrincipalConnection D) (x : TangentBundle J P) := Ω.omega x.1 x.2

set_option maxHeartbeats 900000 in
theorem readOmega_smooth (Ω : PrincipalConnection D) :
    let _ := D.smoothTotal
    ContMDiff T K ∞ (readOmega D Ω) := by
  let _ := D.smoothTotal
  dsimp only
  intro x
  let f := chartAt E x.1
  let e := chartAt (ModelProd E E) x
  have he : ContMDiffAt T T ∞ e x :=
    (contMDiffOn_chart (I := T)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))
  have h₀ : (e x).1 ∈ f.target := f.map_source (mem_chart_source _ _)
  have h₁ : ContDiffAt ℝ ∞ (chartForm D Ω x.1) (e x).1 :=
    (Ω.smooth x.1).contDiffAt (f.open_target.mem_nhds h₀)
  have hf : ContMDiffAt T J ∞ (fun q : ModelProd E E => q.1) (e x) :=
    contMDiffAt_iff.mpr ⟨continuous_fst.continuousAt,
      (show ContDiffAt ℝ ∞ (@Prod.fst E E) (e x) from contDiffAt_fst).contDiffWithinAt⟩
  have hg : ContMDiffAt T J ∞ (fun q : ModelProd E E => q.2) (e x) :=
    contMDiffAt_iff.mpr ⟨continuous_snd.continuousAt,
      (show ContDiffAt ℝ ∞ (@Prod.snd E E) (e x) from contDiffAt_snd).contDiffWithinAt⟩
  have h₂ := (h₁.contMDiffAt.comp (e x) hf).clm_apply hg
  refine (h₂.comp x he).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.eventually_mem (mem_chart_source _ _)] with y hy
  have hm : (e y).1 ∈ f.target := (TangentBundle.mem_chart_target_iff _ x).mp (e.map_source hy)
  have h := tangentMap_chart_symm (p := x)
    (q := (⟨(e y).1,(e y).2⟩ : TangentBundle J E)) hm
  exact congrArg (readOmega D Ω) (h.trans (e.left_inv hy)).symm

theorem readOmega_fundamental (Ω : PrincipalConnection D) (x : P × G.model) :
    readOmega D Ω (fundamentalMap D x) = x.2 := by
  change Ω.omega x.1 (fundamentalEquiv D x.1 x.2).val = _
  rw [omega_vertical,LinearEquiv.symm_apply_apply]

end NonlinearBKNMorphism.ClassicalBundles.Principal
