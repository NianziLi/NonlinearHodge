import ComplexFiberBundle.Geometry.HodgeVariation.GaugeMovingData
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeSections
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open LieAlgebra
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L E : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}
variable {e : L ≃ₗ[ℂ] E} {A : ℕ → ι → ℂ → L →ₗ[ℂ] L}

/-- Two-sided composition as a bounded linear operator on the space
of matrices in the chosen normed model. -/
def frameAction (T S : E →L[ℂ] E) : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
  (ContinuousLinearMap.compL ℂ E E E T).comp ((ContinuousLinearMap.compL ℂ E E E).flip S)

omit [FiniteDimensional ℂ E] in
theorem frameAction_apply (T S B : E →L[ℂ] E) :
    frameAction T S B = T.comp (B.comp S) := rfl

omit [FiniteDimensional ℂ E] in
theorem tendsto_frameAction {Y : Type*} {p : Filter Y}
    {T S : Y → E →L[ℂ] E} {t s : E →L[ℂ] E}
    (hT : Tendsto T p (𝓝 t)) (hS : Tendsto S p (𝓝 s)) :
    Tendsto (fun y => frameAction (T y) (S y)) p (𝓝 (frameAction t s)) := by
  have hc : Continuous (fun q : (E →L[ℂ] E) × (E →L[ℂ] E) =>
      frameAction q.1 q.2) := by
    unfold frameAction
    fun_prop
  exact (hc.tendsto _).comp (hT.prodMk_nhds hS)

omit [FiniteDimensional ℂ L] in
theorem MovingAdjoint.sections (h : MovingAdjoint e P A) :
    MovingSections j (fun n i z => readMap e (A n i z)) := by
  refine ⟨h.hol,?_⟩
  intro i k x hi hk
  obtain ⟨φ,T,S,hφ,hT,hS,ht⟩ := h.glue i k x hi hk
  exact ⟨φ,fun p => frameAction (T p) (S p),_,hφ,tendsto_frameAction hT hS,ht⟩

omit [FiniteDimensional ℂ L] in
@[simp] theorem readMap_smul (e : L ≃ₗ[ℂ] E) (a : ℂ) (A : L →ₗ[ℂ] L) :
    readMap e (a • A) = a • readMap e A := by
  ext
  simp

omit [FiniteDimensional ℂ L] in
/-- Scaling by a sequence of constants and passing to a subsequence
preserve the moving holomorphic and intertwining equations. -/
theorem MovingAdjoint.scaled (h : MovingAdjoint e P A) {m : ℕ → ℕ}
    (hm : StrictMono m) (r : ℕ → ℝ) :
    MovingAdjoint e P (fun n i z => (r n : ℂ) • A (m n) i z) := by
  constructor
  · intro i z hz
    simp only [readMap_smul]
    exact (h.sections.scaled hm r).hol i z hz
  · intro i k x hi hk
    obtain ⟨φ,T,S,hφ,hT,hS,ht⟩ := h.glue i k x hi hk
    let f := Prod.map m (id : ℂ → ℂ)
    have hf : Tendsto f (atTop ×ˢ 𝓝 (j.e i x)) (atTop ×ˢ 𝓝 (j.e i x)) :=
      hm.tendsto_atTop.prodMap tendsto_id
    refine ⟨φ ∘ f,T ∘ f,S ∘ f,hφ.comp hf,hT.comp hf,hS.comp hf,?_⟩
    filter_upwards [hf.eventually ht] with p hp
    simp only [readMap_smul,Function.comp_apply]
    change (r p.1 : ℂ) • readMap e (A (f p).1 i (f p).2) =
      frameAction (T (f p)) (S (f p)) ((r p.1 : ℂ) • readMap e (A (f p).1 k (φ (f p))))
    rw [map_smul,hp,frameAction_apply]
  · intro i z hz
    obtain ⟨u,v,hu,hv,he⟩ := h.higgs i z hz
    refine ⟨u ∘ m,v ∘ m,hu.comp hm.tendsto_atTop,hv.comp hm.tendsto_atTop,?_⟩
    filter_upwards [hm.tendsto_atTop.eventually he] with n hn
    intro w
    simp only [Function.comp_apply,LinearMap.smul_apply,hn,lie_smul]

omit [FiniteDimensional ℂ L] in
/-- Continuity of the bracket in the fixed finite dimensional model. -/
theorem tendsto_bracket {Y : Type*} {p : Filter Y}
    {u v : Y → L} {a b : L} (hu : Tendsto (fun y => e (u y)) p (𝓝 (e a)))
    (hv : Tendsto (fun y => e (v y)) p (𝓝 (e b))) :
    Tendsto (fun y => e ⁅u y,v y⁆) p (𝓝 (e ⁅a,b⁆)) := by
  let B := LinearMap.mk₂ ℂ (fun x y : E => e ⁅e.symm x,e.symm y⁆)
    (by intros; simp [add_lie]) (by intros; simp [smul_lie])
    (by intros; simp [lie_add]) (by intros; simp [lie_smul])
  let D : E →L[ℂ] E →L[ℂ] E :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap
  have hB (x y : L) : D (e x) (e y) = e ⁅x,y⁆ := by
    change e ⁅e.symm (e x),e.symm (e y)⁆ = _
    simp
  simpa only [Function.comp_apply,hB] using tendsto_apply_linear ((D.continuous.tendsto _).comp hu) hv

omit [FiniteDimensional ℂ L] in
theorem scalar_read_limit {Y : Type*} {p : Filter Y}
    {C : Y → L →ₗ[ℂ] L} {D : L →ₗ[ℂ] L}
    (h : Tendsto (fun y => readMap e (C y)) p (𝓝 (readMap e D)))
    (u : L) (l : L →ₗ[ℂ] ℂ) :
    Tendsto (fun y => l (C y u)) p (𝓝 (l (D u))) := by
  let lin := (l.comp e.symm.toLinearMap).toContinuousLinearMap
  have hlin (x : L) : lin (e x) = l x := by
    change l (e.symm (e x)) = _
    simp
  simpa only [Function.comp_def,readMap_apply,LinearEquiv.symm_apply_apply,hlin] using
    (lin.continuous.tendsto _).comp
      (tendsto_apply_linear h (tendsto_const_nhds (x := e u)))

end ComplexFiberBundle.Geometry.HodgeVariation.GaugeIso
end
