import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AdmissibleSuspensions
import NonlinearBKNMorphism.Geometry.HarmonicMetric.SmoothHiggsMap

/-! Proposition 5.22, passage from the two fibrewise identities to a
morphism in the actual category of nonlinear Higgs bundles. All chart
data below belong to one object at a time. -/

noncomputable section
open CategoryTheory Filter NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold Topology

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonRealization

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

local notation "J(" M ")" => 𝓘(ℂ,ComplexManifold.model M)
local notation "ι" => Complex.I

variable {B : KahlerBase.{0}} {I : Type}

/-- Common choices of local flat sections in base coordinates. Only
their germs at the selected base points enter the tangent calculation. -/
structure Sheets (B : KahlerBase.{0}) (I : Type) where
  lift : I → B.S.model → B.Cover
  center : I → B.S.model

abbrev Coeff (X : ReductiveOfKahlerType B) (I : Type) :=
  I → B.S.model → X.Y.carrier → X.Y.model

variable (A : Sheets B I) (X : ReductiveOfKahlerType B)

def chartMap (H : HiggsMorphisms.Object B.S) (e : X.Total ≃ H.total.carrier)
    (i : I) (y : X.Y.carrier) (z : B.S.model × X.Y.model) : H.total.carrier :=
  e (X.bracket (A.lift i z.1) ((extChartAt J(X.Y) y).symm z.2))

def origin (i : I) (y : X.Y.carrier) : B.S.model × X.Y.model :=
  (A.center i,extChartAt J(X.Y) y y)

/-- A real product frame in the holomorphic total space. The graph
condition specifies its Dolbeault operator. The vertical comparison
specifies the Higgs field in the same frame. -/
structure Frame (H : HiggsMorphisms.Object B.S) (e : X.Total ≃ H.total.carrier)
    (Γ Φ : Coeff X I) (i : I) (y : X.Y.carrier) (x : H.total.carrier) where
  inv : H.total.model → B.S.model × X.Y.model
  D : (B.S.model × X.Y.model) ≃L[ℝ] H.total.model
  centered : inv (extChartAt J(H.total) x x) = origin A X i y
  dinv : HasFDerivAt inv D.symm.toContinuousLinearMap (extChartAt J(H.total) x x)
  continuous : ContinuousAt (chartMap A X H e i y) (origin A X i y)
  direct : HasFDerivAt ((extChartAt J(H.total) x) ∘ chartMap A X H e i y)
    D.toContinuousLinearMap (origin A X i y)
  inverse : ∀ᶠ z in 𝓝 (extChartAt J(H.total) x x),
    chartMap A X H e i y (inv z) = (extChartAt J(H.total) x).symm z
  vertical : ∀ u, D (0,ι • u) = ι • D (0,u)
  graph : ∀ v, D (v,0) + ι • D (ι • v,0) + (2:ℝ) • D (0,Γ i v y) = 0
  theta : ∀ v : B.S.model, H.theta x v = D (0,Φ i v y)

/-- An object-level realization of given operator coefficients on the
actual path-class suspension. No morphism or naturality data occur. -/
structure Realization (Γ Φ : Coeff X I) where
  obj : HiggsMorphisms.Object B.S
  e : X.Total ≃ obj.total.carrier
  over : ∀ t, obj.projection (e t) = (X.projection t).as
  cover : ∀ t, ∃ i y, X.bracket (A.lift i (A.center i)) y = t
  frame : ∀ i y x, x = e (X.bracket (A.lift i (A.center i)) y) →
    Frame A X obj e Γ Φ i y x

variable {A X} {Y : ReductiveOfKahlerType B} {Γ Φ : Coeff X I} {Γ' Φ' : Coeff Y I}
    (P : Realization A X Γ Φ) (Q : Realization A Y Γ' Φ') (F : FlatMorphism X Y)

def totalMap : P.obj.total.carrier → Q.obj.total.carrier :=
  Q.e ∘ F.onTotal ∘ P.e.symm

theorem totalMap_mk (p : B.Cover) (y : X.Y.carrier) :
    totalMap P Q F (P.e (X.bracket p y)) = Q.e (Y.bracket p (F.ψ y)) := by
  simp only [totalMap,Function.comp_apply,Equiv.symm_apply_apply,FlatMorphism.onTotal_bracket]

theorem totalMap_over (x : P.obj.total.carrier) :
    Q.obj.projection (totalMap P Q F x) = P.obj.projection x := by
  obtain ⟨t,rfl⟩ := P.e.surjective x
  simp only [totalMap,Function.comp_apply,Equiv.symm_apply_apply,P.over,Q.over,F.overBase]

def Intertwines (G : Coeff X I) (H : Coeff Y I) : Prop :=
  ∀ i v y, mfderiv J(X.Y) J(Y.Y) F.ψ y (G i v y) = H i v (F.ψ y)

theorem totalMap_higgs_at (hΓ : Intertwines F Γ Γ') (hΦ : Intertwines F Φ Φ')
    (x : P.obj.total.carrier) :
    MDifferentiableAt J(P.obj.total) J(Q.obj.total) (totalMap P Q F) x ∧
      ∀ v : B.S.model, mfderiv J(P.obj.total) J(Q.obj.total) (totalMap P Q F) x
        (P.obj.theta x v) = Q.obj.theta (totalMap P Q F x) v := by
  obtain ⟨i,y,e⟩ := P.cover (P.e.symm x)
  have hx : x = P.e (X.bracket (A.lift i (A.center i)) y) := by rw [e,P.e.apply_symm_apply]
  have hy : totalMap P Q F x = Q.e (Y.bracket (A.lift i (A.center i)) (F.ψ y)) := by
    rw [hx,totalMap_mk]
  let a := P.frame i y x hx
  let b := Q.frame i (F.ψ y) (totalMap P Q F x) hy
  let u := chartAt P.obj.total.model x
  let r := chartAt X.Y.model y
  let s := chartAt Y.Y.model (F.ψ y)
  let ψ := writtenInExtChartAt J(X.Y) J(Y.Y) y F.ψ
  let dψ : X.Y.model →L[ℂ] Y.Y.model := mfderiv J(X.Y) J(Y.Y) F.ψ y
  have hψ : HasFDerivAt ψ dψ (r y) := (F.ψ.holomorphic y).hasMFDerivAt.2.hasFDerivAt (by simp)
  have h₀ : ψ (r y) = s (F.ψ y) := by
    change s (F.ψ (r.symm (r y))) = _
    rw [r.left_inv (mem_chart_source _ _)]
  let j := fun z : B.S.model × X.Y.model => (z.1,ψ z.2)
  have hct : ContinuousAt (j ∘ a.inv) (u x) := by
    apply ContinuousAt.comp _ a.dinv.continuousAt
    rw [a.centered]
    have hp : ContinuousAt (ψ ∘ Prod.snd) (origin A X i y) := by
      apply ContinuousAt.comp _ continuousAt_snd
      exact hψ.continuousAt
    exact continuousAt_fst.prodMk hp
  have hj : j (a.inv (u x)) = origin A Y i (F.ψ y) := by
    change j (a.inv (extChartAt J(P.obj.total) x x)) = _
    rw [a.centered]
    exact Prod.ext rfl h₀
  let T := chartMap A Y Q.obj Q.e i (F.ψ y)
  have eq : (totalMap P Q F) ∘ u.symm =ᶠ[𝓝 (u x)] T ∘ (j ∘ a.inv) := by
    have hy₁ : ContinuousAt (fun z => (a.inv z).2) (u x) :=
      continuousAt_snd.comp a.dinv.continuousAt
    have hy₂ : ContinuousAt (fun z => F.ψ (r.symm (a.inv z).2)) (u x) := by
      change ContinuousAt ((F.ψ ∘ r.symm) ∘ (fun z => (a.inv z).2)) (u x)
      apply ContinuousAt.comp _ hy₁
      change ContinuousAt _ (a.inv (extChartAt J(P.obj.total) x x)).2
      rw [a.centered]
      have hr := r.symm.continuousAt (r.map_source (mem_chart_source _ _))
      have hf : ContinuousAt F.ψ (r.symm (r y)) := (F.ψ.holomorphic _).continuousAt
      exact hf.comp hr
    have hy₃ : F.ψ (r.symm (a.inv (u x)).2) ∈ s.source := by
      change F.ψ (r.symm (a.inv (extChartAt J(P.obj.total) x x)).2) ∈ _
      rw [a.centered]
      change F.ψ (r.symm (r y)) ∈ _
      rw [r.left_inv (mem_chart_source _ _)]
      exact mem_chart_source _ _
    filter_upwards [a.inverse,hy₂.eventually (s.open_source.eventually_mem hy₃)] with z hz hz'
    change totalMap P Q F ((extChartAt J(P.obj.total) x).symm z) = _
    rw [← hz]
    unfold chartMap
    rw [totalMap_mk]
    change _ = Q.e (Y.bracket (A.lift i (a.inv z).1) (s.symm (s (F.ψ (r.symm (a.inv z).2)))))
    rw [s.left_inv hz']
    rfl
  have hc : ContinuousAt (totalMap P Q F) x := by
    have ht : ContinuousAt T ((j ∘ a.inv) (u x)) := by
      rw [Function.comp_apply,hj]
      exact b.continuous
    have hf : ContinuousAt ((totalMap P Q F) ∘ u.symm) (u x) :=
      (ht.comp hct).congr eq.symm
    have hm := mem_chart_source P.obj.total.model x
    apply (hf.comp (u.continuousAt hm)).congr
    filter_upwards [u.open_source.eventually_mem hm] with t ht'
    exact congrArg (totalMap P Q F) (u.left_inv ht')
  let C : HiggsMorphisms.SmoothProductMapAt B.S (totalMap P Q F) x X.Y.model Y.Y.model :=
    { sourceChart := a.inv
      targetChart := extChartAt J(Q.obj.total) (totalMap P Q F x) ∘ T
      fiber := ψ
      sourceDerivative := a.D
      targetDerivative := b.D.toContinuousLinearMap
      fiberDerivative := dψ
      source_differentiates := a.dinv
      target_differentiates := by
        change HasFDerivAt _ _ (j (a.inv (u x)))
        rw [hj]
        exact b.direct
      fiber_differentiates := by rw [a.centered]; exact hψ
      represents := eq.mono fun _ h => congrArg (extChartAt J(Q.obj.total) (totalMap P Q F x)) h
      continuous := hc
      sourceCoeff := fun v => Γ i v y
      targetCoeff := fun v => Γ' i v (F.ψ y)
      source_vertical := a.vertical
      target_vertical := b.vertical
      source_graph := a.graph
      target_graph := b.graph }
  have hhol := C.holomorphicAt (fun v => hΓ i v y)
  refine ⟨hhol,fun v => ?_⟩
  rw [a.theta,b.theta,← hΦ i v y]
  exact C.deriv_vertical hhol (Φ i v y)

end ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonRealization
end
