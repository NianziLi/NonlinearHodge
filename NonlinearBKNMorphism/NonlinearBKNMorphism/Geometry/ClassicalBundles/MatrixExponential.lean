import NonlinearBKNMorphism.Geometry.Correspondence.MatrixHolomorphic

/-!
# Exponential charts on the closed matrix groups of Definition 5.20

The exponential is obtained from the entire flow in the algebra of
matrix and inverse-matrix coordinates. Commutativity of left and right
multiplication gives the one-parameter subgroup law for every complex
time. Translating the local inverse at the identity gives the atlas.
-/

noncomputable section
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup

open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open Set Filter NormedSpace Topology
open scoped ContDiff Manifold Topology

variable (G : ReductiveGroup)
local notation "E" => Slot G.n → ℂ

theorem exponential_line (a : G.Lie) (r t : ℂ) :
    G.ambientMul (G.ambientLaw.exponential (r • a)) (G.ambientLaw.exponential (t • a)) =
      G.ambientLaw.exponential ((r + t) • a) := by
  let A := G.ambientLaw.generator a
  have h (x : E) : Commute (G.ambientMul x) A := by
    apply ContinuousLinearMap.ext
    intro y
    exact (G.ambientMul_assoc x y a.val).symm
  let x := G.ambientLaw.exponential (r • a)
  have hc : Commute (G.ambientMul x) (t • A) := by
    apply ContinuousLinearMap.ext
    intro v
    change G.ambientMul x (t • A v) = t • A (G.ambientMul x v)
    rw [map_smul]
    exact congrArg (t • ·) (DFunLike.congr_fun (h x).eq v)
  have ht : Commute (t • A) (r • A) := by
    apply ContinuousLinearMap.ext
    intro v
    change t • A (r • A v) = r • A (t • A v)
    rw [map_smul,map_smul,smul_comm]
  have he := DFunLike.congr_fun hc.exp_right.eq G.ambientLaw.e
  change G.ambientMul x (exp (t • A) G.ambientLaw.e) =
    exp (t • A) (G.ambientMul x (G.coord 1)) at he
  rw [G.ambientMul_one] at he
  refine Eq.trans (b := G.ambientMul x (exp (t • A) G.ambientLaw.e)) ?_ (he.trans ?_)
  · exact congrArg (fun B : E →L[ℂ] E => G.ambientMul x (exp B G.ambientLaw.e))
      (map_smul G.ambientLaw.generator t a)
  · change exp (t • A) x = exp (G.ambientLaw.generator ((r + t) • a)) G.ambientLaw.e
    have hs : G.ambientLaw.generator ((r + t) • a) = t • A + r • A :=
      (map_smul G.ambientLaw.generator (r + t) a).trans
        (by change (r + t) • A = _; rw [add_comm,add_smul])
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [hs,exp_add_of_commute ht]
    change exp (t • A) x = exp (t • A) (exp (r • A) G.ambientLaw.e)
    exact congrArg (fun B : E →L[ℂ] E => exp (t • A) (exp B G.ambientLaw.e))
      (map_smul G.ambientLaw.generator r a)

/-- The original subgroup, equipped with its affine coordinate topology. -/
def MatrixCarrier := G.Points

instance : Group G.MatrixCarrier := inferInstanceAs (Group G.Points)

def embed (x : G.MatrixCarrier) : E := G.coord x

instance : TopologicalSpace G.MatrixCarrier := TopologicalSpace.induced G.embed inferInstance

theorem embedding : IsEmbedding G.embed := ⟨⟨rfl⟩,G.coord_injective⟩

instance : T2Space G.MatrixCarrier := G.embedding.t2Space

instance : SecondCountableTopology G.MatrixCarrier := G.embedding.secondCountableTopology

theorem embed_mul (x y : G.MatrixCarrier) :
    G.embed (x * y) = G.ambientMul (G.embed x) (G.embed y) :=
  (G.ambientMul_coord x y).symm

def swapBlocks : E →L[ℂ] E :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (!i.1,i.2))

theorem embed_inv (x : G.MatrixCarrier) : G.embed x⁻¹ = G.swapBlocks (G.embed x) := by
  funext ⟨j,i,k⟩
  change entries (show G.Points from x).val⁻¹ (j,i,k) = entries (show G.Points from x).val (!j,i,k)
  cases j
  · simp [entries]
  · rfl

instance : IsTopologicalGroup G.MatrixCarrier where
  continuous_mul := G.embedding.continuous_iff.mpr (by
    change Continuous (fun x : G.MatrixCarrier × G.MatrixCarrier => G.embed (x.1 * x.2))
    simp only [G.embed_mul]
    exact (G.ambientMul.continuous.comp (G.embedding.continuous.comp continuous_fst)).clm_apply
      (G.embedding.continuous.comp continuous_snd))
  continuous_inv := G.embedding.continuous_iff.mpr (by
    change Continuous (fun x : G.MatrixCarrier => G.embed x⁻¹)
    simp only [G.embed_inv]
    exact G.swapBlocks.continuous.comp G.embedding.continuous)

def matrixExp (a : G.Lie) : G.MatrixCarrier := G.param 1 a

theorem embed_exp (a : G.Lie) : G.embed (G.matrixExp a) = G.ambientLaw.exponential a :=
  (G.coord_param 1 a).trans (G.one_ambientMul _)

theorem matrixExp_zero : G.matrixExp 0 = 1 := by
  apply G.embedding.injective
  exact (G.embed_exp 0).trans G.ambientLaw.exp_zero

theorem matrixExp_line (a : G.Lie) (r t : ℂ) :
    G.matrixExp (r • a) * G.matrixExp (t • a) = G.matrixExp ((r + t) • a) := by
  apply G.embedding.injective
  rw [embed_mul,embed_exp,embed_exp,embed_exp,exponential_line]

theorem matrixExp_continuous : Continuous G.matrixExp :=
  G.embedding.continuous_iff.mpr (G.param_diff 1).continuous

/-- A holomorphic logarithm on an open ambient neighborhood, inverted on
group points. Its inverse near zero is the original flow exponential. -/
structure LogPatch where
  log : E → G.Lie
  dom : Set (Slot G.n → ℂ)
  cod : Set G.Lie
  dom_open : IsOpen dom
  cod_open : IsOpen cod
  unit : G.embed 1 ∈ dom
  zero : 0 ∈ cod
  analytic : AnalyticOnNhd ℂ log dom
  left : ∀ x : G.MatrixCarrier, G.embed x ∈ dom → G.matrixExp (log (G.embed x)) = x
  right : ∀ v ∈ cod, log (G.embed (G.matrixExp v)) = v

theorem exists_logPatch : Nonempty G.LogPatch := by
  obtain ⟨c⟩ := G.ambientLaw.exists_log
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (c.right.and (c.diff.eventually (by simp)))
  obtain ⟨V,hV,hv,h0⟩ := mem_nhds_iff.mp c.left
  refine ⟨⟨c.log,U,V,ho,hv,hx,h0,?_,?_,?_⟩⟩
  · apply MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    exact fun _ h => ((hU h).2.differentiableAt one_ne_zero).differentiableWithinAt
  · intro x h
    apply G.embedding.injective
    exact (G.embed_exp _).trans ((hU h).1 (mem_range_self _))
  · intro v h
    rw [embed_exp]
    exact hV h

def logPatch : G.LogPatch := Classical.choice G.exists_logPatch

namespace LogPatch

variable {G} (c : G.LogPatch)

def identityChart : OpenPartialHomeomorph G.MatrixCarrier G.Lie where
  toFun x := c.log (G.embed x)
  invFun := G.matrixExp
  source := {x | G.embed x ∈ c.dom ∧ c.log (G.embed x) ∈ c.cod}
  target := {v | v ∈ c.cod ∧ G.embed (G.matrixExp v) ∈ c.dom}
  map_source' := by
    intro x h
    exact ⟨h.2,by rw [c.left _ h.1]; exact h.1⟩
  map_target' := by
    intro v h
    exact ⟨h.2,by rw [c.right _ h.1]; exact h.1⟩
  left_inv' := fun x h => c.left x h.1
  right_inv' := fun v h => c.right v h.1
  open_source := by
    refine isOpen_iff_mem_nhds.mpr fun x h => ?_
    have ha := (c.analytic _ h.1).continuousAt.comp G.embedding.continuous.continuousAt
    exact inter_mem (G.embedding.continuous.continuousAt.preimage_mem_nhds
      (c.dom_open.mem_nhds h.1)) (ha.preimage_mem_nhds (c.cod_open.mem_nhds h.2))
  open_target := c.cod_open.inter (c.dom_open.preimage
    (G.embedding.continuous.comp G.matrixExp_continuous))
  continuousOn_toFun := fun _ h =>
    ((c.analytic _ h.1).continuousAt.comp G.embedding.continuous.continuousAt).continuousWithinAt
  continuousOn_invFun := G.matrixExp_continuous.continuousOn

theorem log_unit : c.log (G.embed 1) = 0 := by
  simpa only [G.matrixExp_zero] using c.right 0 c.zero

theorem identity_mem : 1 ∈ c.identityChart.source :=
  ⟨c.unit,c.log_unit.symm ▸ c.zero⟩

end LogPatch

/-- Every inverse chart is the global exponential, translated on the left. -/
def matrixChart (x : G.MatrixCarrier) : OpenPartialHomeomorph G.MatrixCarrier G.Lie :=
  (Homeomorph.mulLeft x).symm.toOpenPartialHomeomorph.trans G.logPatch.identityChart

theorem matrixChart_read (x y : G.MatrixCarrier) :
    G.matrixChart x y = G.logPatch.log (G.embed (x⁻¹ * y)) := rfl

theorem matrixChart_back (x : G.MatrixCarrier) (z : G.Lie) :
    (G.matrixChart x).symm z = x * G.matrixExp z := rfl

theorem matrixChart_self (x : G.MatrixCarrier) : G.matrixChart x x = 0 := by
  rw [matrixChart_read,inv_mul_cancel,G.logPatch.log_unit]

theorem matrixChart_mem (x : G.MatrixCarrier) : x ∈ (G.matrixChart x).source := by
  refine ⟨mem_univ _,?_⟩
  change x⁻¹ * x ∈ G.logPatch.identityChart.source
  rw [inv_mul_cancel]
  exact G.logPatch.identity_mem

instance matrixAtlas : ChartedSpace G.Lie G.MatrixCarrier where
  atlas := range G.matrixChart
  chartAt := G.matrixChart
  mem_chart_source := G.matrixChart_mem
  chart_mem_atlas _ := mem_range_self _

theorem embed_chart_back (g : G.MatrixCarrier) :
    Differentiable ℂ (G.embed ∘ (G.matrixChart g).symm) := by
  change Differentiable ℂ (fun z => G.embed ((G.matrixChart g).symm z))
  simp only [matrixChart_back,embed_mul,embed_exp]
  exact (G.ambientMul (G.embed g)).differentiable.comp G.ambientLaw.exp_diff

theorem chart_differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : G.MatrixCarrier) {p : F → G.MatrixCarrier} {x : F}
    (hx : p x ∈ (G.matrixChart g).source) (hp : DifferentiableAt ℂ (G.embed ∘ p) x) :
    DifferentiableAt ℂ (G.matrixChart g ∘ p) x := by
  have h : G.embed (g⁻¹ * p x) ∈ G.logPatch.dom := hx.2.1
  have hd := (G.logPatch.analytic _ h).differentiableAt
  rw [embed_mul] at hd
  change DifferentiableAt ℂ (fun t => G.matrixChart g (p t)) x
  simp only [matrixChart_read,embed_mul]
  exact hd.comp x ((G.ambientMul (G.embed g⁻¹)).differentiableAt.comp x hp)

theorem chart_analyticAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (g : G.MatrixCarrier) {p : F → G.MatrixCarrier} {x : F}
    (hx : p x ∈ (G.matrixChart g).source) (hp : Differentiable ℂ (G.embed ∘ p)) :
    AnalyticAt ℂ (G.matrixChart g ∘ p) x := by
  have hc : Continuous p := G.embedding.continuous_iff.mpr hp.continuous
  have ho := (G.matrixChart g).open_source.preimage hc
  exact MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (fun z hz => (G.chart_differentiableAt g hz (hp z)).differentiableWithinAt) x hx

instance matrixManifold : IsManifold 𝓘(ℂ,G.Lie) ⊤ G.MatrixCarrier := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ z hz
  have h : (G.matrixChart x).symm z ∈ (G.matrixChart y).source := hz.1.2
  exact (G.chart_analyticAt y h (G.embed_chart_back x)).contDiffAt.contDiffWithinAt

/-- The closed matrix group with its complex analytic atlas. -/
def manifold : ComplexManifold.{0} where
  carrier := G.MatrixCarrier
  model := G.Lie

instance manifoldGroup : Group G.manifold.carrier := inferInstanceAs (Group G.MatrixCarrier)

local notation "I" => 𝓘(ℂ,G.Lie)

theorem matrixExp_holomorphic : MDifferentiable I I G.matrixExp := by
  intro x
  refine ⟨G.matrixExp_continuous.continuousAt.continuousWithinAt,?_⟩
  have h : Differentiable ℂ (G.embed ∘ G.matrixExp) := G.param_diff 1
  exact (G.chart_differentiableAt _ (G.matrixChart_mem _) (h x)).differentiableWithinAt

theorem matrixMul_holomorphic :
    MDifferentiable (ModelWithCorners.prod I I) I
      (fun p : G.MatrixCarrier × G.MatrixCarrier => p.1 * p.2) := by
  rintro ⟨x,y⟩
  refine ⟨continuous_mul.continuousAt.continuousWithinAt,?_⟩
  let p := fun z : G.Lie × G.Lie => (G.matrixChart x).symm z.1 * (G.matrixChart y).symm z.2
  have hd : Differentiable ℂ (G.embed ∘ p) := by
    change Differentiable ℂ (fun z : G.Lie × G.Lie =>
      G.embed ((G.matrixChart x).symm z.1 * (G.matrixChart y).symm z.2))
    simp only [embed_mul]
    exact (G.ambientMul.differentiable.comp
      ((G.embed_chart_back x).comp differentiable_fst)).clm_apply
        ((G.embed_chart_back y).comp differentiable_snd)
  let z := (G.matrixChart x x,G.matrixChart y y)
  have hz : p z ∈ (G.matrixChart (x*y)).source := by
    change (G.matrixChart x).symm (G.matrixChart x x) *
      (G.matrixChart y).symm (G.matrixChart y y) ∈ _
    rw [(G.matrixChart x).left_inv (G.matrixChart_mem x),
      (G.matrixChart y).left_inv (G.matrixChart_mem y)]
    exact G.matrixChart_mem _
  exact (G.chart_differentiableAt (x*y) hz (hd z)).differentiableWithinAt

theorem matrixInv_holomorphic : MDifferentiable I I (fun x : G.MatrixCarrier => x⁻¹) := by
  intro x
  refine ⟨continuous_inv.continuousAt.continuousWithinAt,?_⟩
  let p := fun z : G.Lie => ((G.matrixChart x).symm z)⁻¹
  have hd : Differentiable ℂ (G.embed ∘ p) := by
    change Differentiable ℂ (fun z : G.Lie => G.embed ((G.matrixChart x).symm z)⁻¹)
    simp only [embed_inv]
    exact G.swapBlocks.differentiable.comp (G.embed_chart_back x)
  have hz : p (G.matrixChart x x) ∈ (G.matrixChart x⁻¹).source := by
    change ((G.matrixChart x).symm (G.matrixChart x x))⁻¹ ∈ _
    rw [(G.matrixChart x).left_inv (G.matrixChart_mem x)]
    exact G.matrixChart_mem _
  exact (G.chart_differentiableAt x⁻¹ hz (hd _)).differentiableWithinAt

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
