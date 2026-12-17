import ComplexFiberBundle.Geometry.KahlerFibrations.CompatibleUnitaryAtlases
import ComplexFiberBundle.Geometry.ChernConnections.ChernManifoldGeometry
import ComplexFiberBundle.Geometry.KahlerFibrations.KillingJetUniqueness
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Canonical

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {X S Y E B V : Type u} {ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [T2Space X] [SecondCountableTopology X]
  [T2Space S] [SecondCountableTopology S]
  [T2Space Y] [SecondCountableTopology Y]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
  [IsManifold 𝓘(ℂ,V) ∞ Y] [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {f : X → S} {m : KahlerMetric V Y}
  {P : UnitaryCharts (E := E) (B := B) f m}
  {K : Symmetries m} {Γ : X → Set (E × E)}

local notation "IX" => 𝓘(ℝ,E)
local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TP" => (ModelWithCorners.tangent IP)
local notation "IA" => (ModelWithCorners.prod TS IY)
local notation "TY" => (ModelWithCorners.tangent IY)


/-- A Dolbeault operator in a given compatible covering. Its local
coefficients are anti-linear on the base and have values in the image
of k ⊗ ℂ. Values outside the base patch can be extended by zero. -/
structure Presented (K : Symmetries m) (Γ : X → Set (E × E))
    (U : {u : UnitaryAtlas P ι // KCompatible K u}) where
  operator : ι → S → ComplexConnections.Conj B →ₗ[ℂ] (Y → V)
  span_mem : ∀ i s b, operator i s b ∈ ComplexSpan K.space
  represents : ∀ i, (U.val.frame i).val.RepresentsGraph
    (fun s b => ⟨operator i s (ComplexConnections.toConj b),span_mem i s _⟩) Γ

variable {U : {u : UnitaryAtlas P ι // KCompatible K u}}
  {W : {w : UnitaryAtlas P κ // KCompatible K w}}

def Presented.atlas (D : Presented K Γ U) :
    FullUnitaryAtlas (B := B) K.space f Γ ι where
  frame i := (U.val.frame i).val
  covers x := by
    obtain ⟨i,hi⟩ := U.val.covers (f x)
    exact ⟨i,((U.val.frame i).val.source_iff x).mpr hi⟩
  operator := D.operator
  span_mem := D.span_mem
  represents := D.represents
  changes := by
    intro i j x hi hj
    exact ⟨asCompatibleManifoldChange P (U.val.frame i) (U.val.frame j) K
      (U.property i j) ⟨((U.val.frame i).val.source_iff x).mp hi,
        ((U.val.frame j).val.source_iff x).mp hj⟩⟩

def Presented.horizontal (D : Presented K Γ U) : X → B → E :=
  D.atlas.horizontal K.direct

theorem Presented.independent (D : Presented K Γ U) (D' : Presented K Γ W)
    (h : EquivalentKCompatibleAtlases K U W) : D.horizontal = D'.horizontal := by
  refine FullUnitaryAtlas.horizontal_eq_of_equivalent K.direct D.atlas D'.atlas ?_
  intro i j x hi hj
  exact ⟨asCompatibleManifoldChange P (U.val.frame i) (W.val.frame j) K
    (h i j).1 ⟨((U.val.frame i).val.source_iff x).mp hi,
      ((W.val.frame j).val.source_iff x).mp hj⟩⟩

/-- The exact regularity condition is joint smoothness of twice the
real part of each coefficient, evaluated on the model fibre. -/
def Presented.Regular (D : Presented K Γ U) : Prop :=
  ∀ i, ContMDiffOn IA TY ∞
    (fun t : TangentBundle IS S × Y =>
      (⟨t.2,D.atlas.realCoefficient K.direct i t.1.proj t.1.snd t.2⟩ : TangentBundle IY Y))
    {t | (t.1.proj,t.2) ∈ (D.atlas.frame i).map.target}

/-- Smoothness as a bundle map over X via smooth plots of f*TS.
In particular one can take the canonical plot on the pullback total space. -/
def SmoothLift (f : X → S) (H : X → B → E) : Prop :=
  ∀ (Q L N : Type u) [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace Q]
    [TopologicalSpace N] [ChartedSpace N Q] (J : ModelWithCorners ℝ L N) (x : Q → X) (b : Q → B) (p : Q),
    ContMDiffAt J IX ∞ x p →
    ContMDiffAt J TS ∞ (fun q => (⟨f (x q),b q⟩ : TangentBundle IS S)) p →
    ContMDiffAt J TX ∞ (fun q => (⟨x q,H (x q) (b q)⟩ : TangentBundle IX X)) p

theorem Presented.smooth (D : Presented K Γ U) (h : D.Regular) :
    SmoothLift f D.horizontal := by
  intro Q L N _ _ _ _ _ J x b p hx hlift
  obtain ⟨i,hi⟩ := D.atlas.covers (x p)
  let A := D.atlas.frame i
  let lift : Q → TangentBundle IS S := fun q => ⟨f (x q),b q⟩
  let pt : Q → S × Y := fun q => A.map (x q)
  let eval : Q → TangentBundle IS S × Y := fun q => (lift q,(pt q).2)
  let R : TangentBundle IS S × Y → TangentBundle IY Y := fun q =>
    ⟨q.2,D.atlas.realCoefficient K.direct i q.1.proj q.1.snd q.2⟩
  let swap := (equivTangentBundleProd IS S IY Y).symm
  let T : Q → TangentBundle IP (S × Y) := fun q => swap (lift q,R (eval q))
  let F := tangentMapWithin IP IX A.map.symm A.map.target
  have hpt : ContMDiffAt J IP ∞ pt p :=
    (A.smooth.contMDiffAt (A.map.open_source.mem_nhds hi)).comp p hx
  have he : ContMDiffAt J IA ∞ eval p := hlift.prodMk (contMDiffAt_snd.comp p hpt)
  have point (q : Q) (hq : x q ∈ A.map.source) : ((lift q).proj,(pt q).2) = pt q :=
    Prod.ext (A.over _ hq).symm rfl
  have oo : IsOpen {q : TangentBundle IS S × Y | (q.1.proj,q.2) ∈ A.map.target} :=
    A.map.open_target.preimage (((FiberBundle.continuous_proj B (TangentSpace IS)).comp
      continuous_fst).prodMk continuous_snd)
  have hr : ContMDiffAt IA TY ∞ R (eval p) :=
    (h i).contMDiffAt (oo.mem_nhds (show eval p ∈ _ from by
      show ((lift p).proj,(pt p).2) ∈ A.map.target
      rw [point p hi]
      exact A.map.map_source hi))
  have hT : ContMDiffAt J TP ∞ T p :=
    ((contMDiff_equivTangentBundleProd_symm (n := ∞)).contMDiffAt).comp p
      (hlift.prodMk (hr.comp p he))
  have oo' : IsOpen (Bundle.TotalSpace.proj ⁻¹' A.map.target : Set (TangentBundle IP _)) :=
    A.map.open_target.preimage (FiberBundle.continuous_proj _ _)
  have hm : T p ∈ (Bundle.TotalSpace.proj ⁻¹' A.map.target : Set (TangentBundle IP _)) := by
    change ((lift p).proj,(pt p).2) ∈ A.map.target
    rw [point p hi]
    exact A.map.map_source hi
  have hF : ContMDiffAt TP TX ∞ F (T p) :=
    (A.inverse_smooth.contMDiffOn_tangentMapWithin (by simp) A.map.open_target.uniqueMDiffOn).contMDiffAt
      (oo'.mem_nhds hm)
  apply (hF.comp p hT).congr_of_eventuallyEq
  filter_upwards [hx.continuousAt.eventually_mem (A.map.open_source.mem_nhds hi)] with q hq
  have hbase : (F (T q)).proj = x q := by
    change A.map.symm ((lift q).proj,(pt q).2) = x q
    rw [point q hq]
    exact A.map.left_inv hq
  refine Bundle.TotalSpace.ext hbase.symm (heq_of_eq ?_)
  unfold Presented.horizontal
  erw [D.atlas.horizontal_eq K.direct i hq]
  change A.localChern K.direct (D.atlas.coeff i) (x q) (b q) =
    mfderivWithin IP IX A.map.symm A.map.target ((lift q).proj,(pt q).2)
      (b q,D.atlas.realCoefficient K.direct i (f (x q)) (b q) (pt q).2)
  rw [point q hq,mfderivWithin_of_mem_nhds (A.map.open_target.mem_nhds (A.map.map_source hq))]
  rfl

theorem Presented.necessary (D : Presented K Γ U) (h : SmoothLift f D.horizontal) :
    D.Regular := by
  intro i p hp
  let A := D.atlas.frame i
  let Q := TangentBundle IS S × Y
  let z : Q → S × Y := fun t => (t.1.proj,t.2)
  let x : Q → X := fun t => A.map.symm (z t)
  let b : Q → B := fun t => t.1.snd
  have hz : ContMDiffAt IA IP ∞ z p :=
    ((Bundle.contMDiffAt_proj _).comp p contMDiffAt_fst).prodMk contMDiffAt_snd
  have hx : ContMDiffAt IA IX ∞ x p :=
    (A.inverse_smooth.contMDiffAt (A.map.open_target.mem_nhds hp)).comp p hz
  have hn : ∀ᶠ t in 𝓝 p, z t ∈ A.map.target :=
    hz.continuousAt.eventually_mem (A.map.open_target.mem_nhds hp)
  have hf (t : Q) (ht : z t ∈ A.map.target) : f (x t) = t.1.proj := by
    rw [← A.over _ (A.map.map_target ht)]
    exact congrArg Prod.fst (A.map.right_inv ht)
  have hl : ContMDiffAt IA TS ∞ (fun q => (⟨f (x q),b q⟩ : TangentBundle IS S)) p := by
    apply (contMDiffAt_fst : ContMDiffAt IA TS ∞ Prod.fst p).congr_of_eventuallyEq
    filter_upwards [hn] with t ht
    exact Bundle.TotalSpace.ext (hf t ht) (heq_of_eq rfl)
  let T : Q → TangentBundle IX X := fun t => ⟨x t,D.horizontal (x t) (b t)⟩
  have hT : ContMDiffAt IA TX ∞ T p := h Q _ _ IA x b p hx hl
  let F := tangentMapWithin IX IP A.map A.map.source
  have oo : IsOpen (Bundle.TotalSpace.proj ⁻¹' A.map.source : Set (TangentBundle IX _)) :=
    A.map.open_source.preimage (FiberBundle.continuous_proj _ _)
  have hF : ContMDiffAt TX TP ∞ F (T p) :=
    (A.smooth.contMDiffOn_tangentMapWithin (by simp) A.map.open_source.uniqueMDiffOn).contMDiffAt
      (oo.mem_nhds (show T p ∈ _ from A.map.map_target hp))
  have he : ContMDiffAt IA TY ∞
      (fun t => (equivTangentBundleProd IS S IY Y (F (T t))).2) p :=
    contMDiffAt_snd.comp p ((contMDiff_equivTangentBundleProd (n := ∞)).contMDiffAt.comp
      p (hF.comp p hT))
  apply ContMDiffAt.contMDiffWithinAt
  apply he.congr_of_eventuallyEq
  filter_upwards [hn] with t ht
  have hy : x t ∈ A.map.source := A.map.map_target ht
  have h0 : A.map (x t) = z t := A.map.right_inv ht
  refine Bundle.TotalSpace.ext (congrArg Prod.snd h0.symm) (heq_of_eq ?_)
  change D.atlas.realCoefficient K.direct i t.1.proj t.1.snd t.2 =
    ((show E →L[ℝ] (B × V) from mfderivWithin IX IP A.map A.map.source (x t))
      (D.atlas.horizontal K.direct (x t) (b t))).2
  have hder : (show E →L[ℝ] (B × V) from mfderivWithin IX IP A.map A.map.source (x t)) =
      (show E →L[ℝ] (B × V) from mfderiv IX IP A.map (x t)) :=
    mfderivWithin_of_mem_nhds (I := IX) (I' := IP) (f := A.map) (A.map.open_source.mem_nhds hy)
  erw [hder]
  have hh := D.atlas.horizontal_in_frame K.direct i hy (b t)
  change ((show E →L[ℝ] (B × V) from mfderiv IX IP A.map (x t)) (D.atlas.horizontal K.direct (x t) (b t))) =
    (b t,D.atlas.realCoefficient K.direct i (f (x t)) (b t) (A.map (x t)).2) at hh
  rw [hh,hf t ht,h0]

open NonlinearHodge.PaperGeometry.MultiComplexRegularity

/-- Preferred charts belong to the coordinate system of Definition 4.11. -/
def adapted (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    {Z : Type u} [TopologicalSpace Z] [ChartedSpace V Z]
    [IsManifold 𝓘(ℂ,V) ∞ Z] [IsManifold 𝓘(ℝ,V) ∞ Z] (z : Z) :
    FiberCoordinate V Z where
  map := chartAt V z
  holomorphic := fun y hy =>
    ((contMDiffOn_chart (I := 𝓘(ℂ,V)) (n := ∞) (x := z)).contMDiffAt
      ((chartAt V z).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  inverse_holomorphic := fun y hy =>
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ,V)) (n := ∞) (x := z)).contMDiffAt
      ((chartAt V z).open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  smooth := fun y hy =>
    (contMDiffOn_chart (I := 𝓘(ℝ,V)) (n := ∞) (x := z)).contMDiffAt
      ((chartAt V z).open_source.mem_nhds hy)
  inverse_smooth := fun y hy =>
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,V)) (n := ∞) (x := z)).contMDiffAt
      ((chartAt V z).open_target.mem_nhds hy)

local notation "JY" => 𝓘(ℂ,V)

theorem chartRegular {a : Y → V} (ha : HolomorphicField a) (e : FiberCoordinate V Y) :
    ContDiffOn ℂ ∞ (fieldIn e a) e.map.target := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  exact differentiableOn_contDiffOn_complex e.map.open_target
    (fun z hz => (ha e z hz).differentiableWithinAt)

theorem sectionRegular {a : Y → V} (ha : HolomorphicField a) :
    ContMDiff JY (ModelWithCorners.tangent JY) ∞ (fun z => (⟨z,a z⟩ : TangentBundle JY Y)) := by
  intro z
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨contMDiffAt_id,?_⟩
  let e := adapted V z
  have hz : z ∈ e.map.source := mem_chart_source V z
  have h1 := (chartRegular ha e).contDiffAt (e.map.open_target.mem_nhds (e.map.map_source hz))
  have h2 := (contMDiffOn_chart (I := JY) (n := ∞) (x := z)).contMDiffAt
    (e.map.open_source.mem_nhds hz)
  apply ((contMDiffAt_iff_contDiffAt.mpr h1).comp z h2).congr_of_eventuallyEq
  filter_upwards [e.map.open_source.mem_nhds hz] with y hy
  change tangentCoordChange JY y z y (a y) = fieldIn e a (e.map y)
  unfold fieldIn
  rw [e.map.left_inv hy]
  have hd := e.holomorphic y hy
  have h3 := congrArg (fun A : V →L[ℝ] V => A (a y)) (mfderiv_real_of_holomorphic hd).mfderiv
  have h4 := mfderiv_chartAt_eq_tangentCoordChange (I := JY)
    (show y ∈ (chartAt V z).source from hy)
  exact (congrArg (fun A : V →L[ℂ] V => A (a y)) h4).symm.trans h3.symm

/-- The vertical Lie derivative of ω = g(J·,·) evaluated on constant
coordinate vectors, in every holomorphic fibre coordinate. -/
def PreservesOmega (m : KahlerMetric V Y) (a : Y → V) : Prop :=
  ∀ (e : FiberCoordinate V Y) (z : V), z ∈ e.map.target →
    ∀ v w : V,
    let A := fieldIn e a
    let g := metricIn e m.tensor
    fderiv ℝ (g (Complex.I • v) w) z (A z) +
      g (Complex.I • fderiv ℝ A z v) w z +
      g (Complex.I • v) (fderiv ℝ A z w) z = 0

theorem preservesOmega (a : K.space) : PreservesOmega m a.val := by
  intro e z hz v w
  have hd := ((K.holomorphic a e z hz).hasFDerivAt.restrictScalars ℝ).fderiv
  have hJ : fderiv ℝ (fieldIn e a.val) z (Complex.I • v) =
      Complex.I • fderiv ℝ (fieldIn e a.val) z v := by
    rw [hd]
    exact map_smul (fderiv ℂ (fieldIn e a.val) z) Complex.I v
  dsimp only
  rw [← hJ]
  exact K.killing a e z hz (Complex.I • v) w

end ComplexFiberBundle.Geometry.ChernConnections.Canonical
end


noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Canonical

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {X S Y E B V : Type u} {ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [T2Space X] [SecondCountableTopology X]
  [T2Space S] [SecondCountableTopology S]
  [T2Space Y] [SecondCountableTopology Y]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
  [IsManifold 𝓘(ℂ,V) ∞ Y] [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {f : X → S} {m : KahlerMetric V Y}
  {P : UnitaryCharts (E := E) (B := B) f m}
  {K : Symmetries m} {Γ : X → Set (E × E)}

local notation "IX" => 𝓘(ℝ,E)
local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TP" => (ModelWithCorners.tangent IP)
local notation "IA" => (ModelWithCorners.prod TS IY)
local notation "TY" => (ModelWithCorners.tangent IY)


variable {U : {u : UnitaryAtlas P ι // KCompatible K u}}
  {W : {w : UnitaryAtlas P κ // KCompatible K w}}

local notation "JY" => 𝓘(ℂ,V)

/-- The Chern connection is characterized by the actual unitary frame
formula. Smoothness is tested on arbitrary plots of the pullback. The
other fields record the purity, relative holomorphicity, and two preserved
tensors of the real horizontal lifting. -/
structure IsChern (D : Presented K Γ U) (H : X → B → E) : Prop where
  smooth : SmoothLift f H
  linear : ∀ x, ∃ l : B →ₗ[ℝ] E, ∀ b, H x b = l b
  projects : ∀ x b, (show E →L[ℝ] B from mfderiv IX IS f x) (H x b) = b
  pure : ∀ x b, ((1/2 : ℝ) • H x b,(1/2 : ℝ) • H x (Complex.I • b)) ∈ Γ x
  frame : ∀ i x, x ∈ (D.atlas.frame i).map.source → ∀ b,
    (show E →L[ℝ] (B × V) from mfderiv IX IP (D.atlas.frame i).map x) (H x b) =
      (b,D.atlas.realCoefficient K.direct i (f x) b ((D.atlas.frame i).map x).2)
  holBlock : ∀ i x, x ∈ (D.atlas.frame i).map.source → ∀ b,
    let d : E →L[ℝ] (B × V) := mfderiv IX IP (D.atlas.frame i).map x
    let z := ((D.atlas.frame i).map x).2
    ComplexConnections.complexifiedValue (d ((1/2 : ℝ) • H x b))
      (d (-((1/2 : ℝ) • H x (Complex.I • b)))) =
       ((b,(conjugate K.space K.direct (D.atlas.coeff i (f x) b)).val z),
         ComplexConnections.toConj (0,(D.atlas.coeff i (f x) b).val z))
  relative : ∀ i s b, ContMDiff JY (ModelWithCorners.tangent JY) ∞
    (fun z => (⟨z,(conjugate K.space K.direct (D.atlas.coeff i s b)).val z⟩ :
      TangentBundle JY Y))
  unitary : ∀ i s b,
    let R := D.atlas.realCoefficient K.direct i s b
    R ∈ K.space ∧ HolomorphicField R ∧ KillingField m R ∧ PreservesOmega m R

theorem Presented.isChern (D : Presented K Γ U) (h : D.Regular) :
    IsChern D D.horizontal where
  smooth := D.smooth h
  linear x := ⟨D.atlas.horizontalLinear K.direct x,fun _ => rfl⟩
  projects := D.atlas.horizontal_projects K.direct
  pure := D.atlas.horizontal_pure K.direct
  frame := fun i x hx => D.atlas.horizontal_in_frame K.direct i hx
  holBlock := fun i x hx => D.atlas.horizontal10_in_frame K.direct i hx
  relative := FullUnitaryAtlas.relative_holomorphic K.direct D.atlas
    (fun a => sectionRegular (K.holomorphic a))
  unitary i s b := by
    let a : K.space := ⟨_, D.atlas.realCoefficient_mem K.direct i s b⟩
    exact ⟨a.property,K.holomorphic a,K.killing a,preservesOmega (K := K) a⟩

theorem IsChern.identified {D : Presented K Γ U} {H : X → B → E} (hh : IsChern D H) :
    H = D.horizontal := by
  funext x b
  obtain ⟨i,hx⟩ := D.atlas.covers x
  have he := hh.frame i x hx b
  let A := D.atlas.frame i
  let L : (B × V) →L[ℝ] E := mfderiv IP IX A.map.symm (A.map x)
  have h0 := congrArg L he
  exact (A.deriv_inverse_left hx (H x b)).symm.trans
    (h0.trans (D.atlas.horizontal_eq K.direct i hx b).symm)

theorem Presented.regular_iff (D : Presented K Γ U) :
    D.Regular ↔ ∃! H, IsChern D H := by
  constructor
  · intro h
    exact ⟨D.horizontal,D.isChern h,fun _ hh => hh.identified⟩
  · rintro ⟨H,hH,_⟩
    apply D.necessary
    rw [← hH.identified]
    exact hH.smooth

/-- No regularity assumptions are needed on the second atlas. Regularity
of the prescribed lift transfers across compatible changes of frame. -/
theorem Presented.change (D : Presented K Γ U) (D' : Presented K Γ W)
    (h : EquivalentKCompatibleAtlases K U W) (H : X → B → E) :
    IsChern D H ↔ IsChern D' H := by
  have he := D.independent D' h
  constructor
  · intro hH
    have eq := hH.identified.trans he
    rw [eq]
    apply D'.isChern
    apply D'.necessary
    rw [← eq]
    exact hH.smooth
  · intro hH
    have eq := hH.identified.trans he.symm
    rw [eq]
    apply D.isChern
    apply D.necessary
    rw [← eq]
    exact hH.smooth

theorem Presented.regularOfFinite (D : Presented K Γ U) [FiniteDimensional ℝ K.space]
    (h : ∀ i, D.atlas.OperatorSmooth i) : D.Regular := by
  let _ : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  exact fun i => D.atlas.smooth_realCoefficient K.direct i (h i)
    (fun a => holomorphic_field_smooth_real a.val (sectionRegular (K.holomorphic a)))

end ComplexFiberBundle.Geometry.ChernConnections.Canonical
end


noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Canonical

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {X S Y E B V : Type u} {ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [T2Space X] [SecondCountableTopology X]
  [T2Space S] [SecondCountableTopology S]
  [T2Space Y] [SecondCountableTopology Y]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
  [IsManifold 𝓘(ℂ,V) ∞ Y] [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {f : X → S} {m : KahlerMetric V Y}
  {P : UnitaryCharts (E := E) (B := B) f m}
  {K : Symmetries m} {Γ : X → Set (E × E)}

local notation "IX" => 𝓘(ℝ,E)
local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TP" => (ModelWithCorners.tangent IP)
local notation "IA" => (ModelWithCorners.prod TS IY)
local notation "TY" => (ModelWithCorners.tangent IY)


open ComplexFiberBundle.Geometry.KahlerFibrations

private theorem coordInjective (e : FiberCoordinate V Y) (y : Y) (hy : y ∈ e.map.source) :
    Function.Injective (show V →L[ℝ] V from mfderiv IY IY e.map y) := by
  have eq : e.map.symm ∘ e.map =ᶠ[𝓝 y] id := by
    filter_upwards [e.map.open_source.mem_nhds hy] with t ht
    exact e.map.left_inv ht
  have hd := eq.mfderiv_eq (I := IY) (I' := IY)
  rw [mfderiv_comp y ((e.inverse_smooth _ (e.map.map_source hy)).mdifferentiableAt (by simp))
      ((e.smooth _ hy).mdifferentiableAt (by simp)), mfderiv_id] at hd
  let L : V →L[ℝ] V := mfderiv IY IY e.map.symm (e.map y)
  let F : V →L[ℝ] V := mfderiv IY IY e.map y
  have h : Function.LeftInverse L F := fun v => congrArg (fun M : V →L[ℝ] V => M v) hd
  exact h.injective

private theorem inverseInjective (e : FiberCoordinate V Y) (z : V) (hz : z ∈ e.map.target) :
    Function.Injective (show V →L[ℝ] V from mfderiv IY IY e.map.symm z) := by
  have eq : e.map ∘ e.map.symm =ᶠ[𝓝 z] id := by
    filter_upwards [e.map.open_target.mem_nhds hz] with t ht
    exact e.map.right_inv ht
  have hd := eq.mfderiv_eq (I := IY) (I' := IY)
  rw [mfderiv_comp z ((e.smooth _ (e.map.map_target hz)).mdifferentiableAt (by simp))
      ((e.inverse_smooth _ hz).mdifferentiableAt (by simp)), mfderiv_id] at hd
  let L : V →L[ℝ] V := mfderiv IY IY e.map (e.map.symm z)
  let F : V →L[ℝ] V := mfderiv IY IY e.map.symm z
  have h : Function.LeftInverse L F := fun v => congrArg (fun M : V →L[ℝ] V => M v) hd
  exact h.injective

private def chartMetric (m : KahlerMetric V Y) (e : FiberCoordinate V Y) (z : V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  let L : V →L[ℝ] V := mfderiv IY IY e.map.symm z
  (((m.tensor (e.map.symm z)).comp L).flip.comp L).flip

private theorem zeroNear (a : K.space) (y : Y)
    (h0 : fieldJet (fieldIn (adapted V y) a.val) (chartAt V y y) = 0) :
    ∀ᶠ z in 𝓝 y, a.val z = 0 := by
  let _ : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let e := adapted V y
  let z := e.map y
  have hy : y ∈ e.map.source := mem_chart_source V y
  have hz : z ∈ e.map.target := e.map.map_source hy
  have hp (v : V) (hv : v ≠ 0) : 0 < chartMetric m e z v v := by
    let L : V →L[ℝ] V := mfderiv IY IY e.map.symm z
    exact m.positive _ (L v) (fun h => hv (inverseInjective e z hz (h.trans (map_zero L).symm)))
  have hs : ContDiffOn ℝ ∞ (fieldIn e a.val) e.map.target :=
    (chartRegular (K.holomorphic a) e).restrict_scalars ℝ
  have h := killingField_zero_near (chartMetric m e) (fieldIn e a.val)
    e.map.open_target hz (fun u w => m.symmetric _ _ _) hp (m.smooth e) hs
    (K.killing a e) h0
  filter_upwards [e.map.open_source.mem_nhds hy,(e.map.continuousAt hy).eventually h]
    with t ht hz'
  unfold fieldIn at hz'
  rw [e.map.left_inv ht] at hz'
  exact coordInjective e t ht (hz'.trans (map_zero _).symm)

private theorem zeroOpen (a : K.space) :
    IsClopen {y : Y | ∀ᶠ z in 𝓝 y, a.val z = 0} := by
  let Z := {y : Y | ∀ᶠ z in 𝓝 y, a.val z = 0}
  have ho : IsOpen Z := by
    have he : Z = interior {z | a.val z = 0} := by
      ext
      exact mem_interior_iff_mem_nhds.symm
    rw [he]
    exact isOpen_interior
  have hc : IsClosed Z := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    let e := adapted V y
    have hm : y ∈ e.map.source := mem_chart_source V y
    have hd : ContDiffOn ℝ ∞ (fieldIn e a.val) e.map.target :=
      (chartRegular (K.holomorphic a) e).restrict_scalars ℝ
    have hs := hd.contDiffAt (e.map.open_target.mem_nhds (e.map.map_source hm))
    have hd' : ContDiffAt ℝ 1 (fderiv ℝ (fieldIn e a.val)) (e.map y) :=
      hs.fderiv_right (by simp)
    have hc : ContinuousAt (fieldJet (fieldIn e a.val)) (e.map y) :=
      hs.continuousAt.prodMk hd'.continuousAt
    have hn : fieldJet (fieldIn e a.val) (e.map y) ≠ 0 :=
      fun he => hy (zeroNear (K := K) a y he)
    have ht : ∀ᶠ z in 𝓝 y, fieldJet (fieldIn e a.val) (e.map z) ≠ 0 :=
      (e.map.continuousAt hm).tendsto (hc.tendsto (isClosed_singleton.isOpen_compl.mem_nhds hn))
    filter_upwards [e.map.open_source.mem_nhds hm,ht] with t h1 h2
    intro h3
    have h4 : ∀ᶠ z in 𝓝 (e.map.symm (e.map t)), a.val z = 0 := by
      rw [e.map.left_inv h1]
      exact h3
    have he : fieldIn e a.val =ᶠ[𝓝 (e.map t)] fun _ => (0 : V) := by
      filter_upwards [(e.map.symm.continuousAt (e.map.map_source h1)).eventually h4] with z hz
      unfold fieldIn
      rw [hz]
      exact map_zero (show V →L[ℝ] V from mfderiv IY IY e.map (e.map.symm z))
    apply h2
    refine Prod.ext he.self_of_nhds ?_
    change fderiv ℝ (fieldIn e a.val) (e.map t) = 0
    rw [he.fderiv_eq]
    simp
  constructor <;> assumption

def symJet (K : Symmetries m) (y : Y) : K.space →ₗ[ℝ] KillingJet V where
  toFun a := fieldJet (fieldIn (adapted V y) a.val) (chartAt V y y)
  map_add' a b := by
    let e := adapted V y
    have hz : chartAt V y y ∈ e.map.target := e.map.map_source (mem_chart_source V y)
    have h (v : K.space) := (((chartRegular (K.holomorphic v) e).restrict_scalars ℝ).contDiffAt
      (e.map.open_target.mem_nhds hz)).differentiableAt (by simp)
    have he : fieldIn e (a+b).val = fieldIn e a.val + fieldIn e b.val := by
      funext z
      exact map_add (show V →L[ℝ] V from mfderiv IY IY e.map (e.map.symm z)) _ _
    change fieldJet (fieldIn e (a+b).val) _ = _
    rw [he]
    exact Prod.ext rfl ((h a).hasFDerivAt.add (h b).hasFDerivAt).fderiv
  map_smul' r a := by
    let e := adapted V y
    have hz : chartAt V y y ∈ e.map.target := e.map.map_source (mem_chart_source V y)
    have h := (((chartRegular (K.holomorphic a) e).restrict_scalars ℝ).contDiffAt
      (e.map.open_target.mem_nhds hz)).differentiableAt (by simp)
    have he : fieldIn e (r • a).val = r • fieldIn e a.val := by
      funext z
      exact map_smul (show V →L[ℝ] V from mfderiv IY IY e.map (e.map.symm z)) r _
    change fieldJet (fieldIn e (r • a).val) _ = _
    rw [he]
    exact Prod.ext rfl (h.hasFDerivAt.const_smul r).fderiv

private theorem zeroComponent (K : Symmetries m) (x : Y) (a : K.space)
    (ha : symJet K x a = 0) : ∀ y ∈ connectedComponent x, a.val y = 0 := by
  let Z := {y : Y | ∀ᶠ z in 𝓝 y, a.val z = 0}
  have hZ : IsClopen Z := zeroOpen (K := K) a
  have hx : x ∈ Z := zeroNear (K := K) a x ha
  intro y hy
  have hm : y ∈ Z := by
    by_contra hn
    have hp : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
    have cover : connectedComponent x ⊆ Z ∪ Zᶜ := fun z _ => Classical.em (z ∈ Z)
    have he := hp Z Zᶜ hZ.isOpen hZ.isClosed.isOpen_compl cover
      ⟨x, mem_connectedComponent, hx⟩ ⟨y, hy, hn⟩
    simp at he
  exact (show ∀ᶠ z in 𝓝 y, a.val z = 0 from hm).self_of_nhds

/-- Finitely many components suffice to make every such real subspace
finite dimensional by first-jet uniqueness. -/
theorem finiteOfRepresentatives (K : Symmetries m) (s : Finset Y)
    (h : ∀ y, ∃ x ∈ s, y ∈ connectedComponent x) :
    FiniteDimensional ℝ K.space := by
  let _ : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let L : K.space →ₗ[ℝ] (s → KillingJet V) := LinearMap.pi fun i => symJet K i.val
  have hi : Function.Injective L := by
    intro a b hab
    have hh : L (a-b) = 0 := by rw [map_sub,hab,sub_self]
    apply sub_eq_zero.mp
    apply Subtype.ext
    funext y
    obtain ⟨x,hx,hy⟩ := h y
    exact zeroComponent K x (a-b) (congrFun hh ⟨x,hx⟩) y hy
  exact FiniteDimensional.of_injective L hi

theorem finiteOfConnected [ConnectedSpace Y] (K : Symmetries m) :
    FiniteDimensional ℝ K.space := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  refine finiteOfRepresentatives K {x} ?_
  intro y
  exact ⟨x,by simp,isPreconnected_univ.subset_connectedComponent (Set.mem_univ x) (Set.mem_univ y)⟩

end ComplexFiberBundle.Geometry.ChernConnections.Canonical
end


noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Canonical

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {X S Y E B V : Type u} {ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [T2Space X] [SecondCountableTopology X]
  [T2Space S] [SecondCountableTopology S]
  [T2Space Y] [SecondCountableTopology Y]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
  [IsManifold 𝓘(ℂ,V) ∞ Y] [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {f : X → S} {m : KahlerMetric V Y}
  {P : UnitaryCharts (E := E) (B := B) f m}
  {K : Symmetries m} {Γ : X → Set (E × E)}

local notation "IX" => 𝓘(ℝ,E)
local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TP" => (ModelWithCorners.tangent IP)
local notation "IA" => (ModelWithCorners.prod TS IY)
local notation "TY" => (ModelWithCorners.tangent IY)


variable {U : {u : UnitaryAtlas P ι // KCompatible K u}}
  {W : {w : UnitaryAtlas P κ // KCompatible K w}}

local notation "JY" => 𝓘(ℂ,V)

open Complex
local notation "JS" => 𝓘(ℂ,B)

/-- Multiplication by i on the real tangent bundle is smooth, as seen
from chart transitions of the underlying complex manifold. -/
private theorem tangentI :
    ContMDiff TS TS ∞ (fun p : TangentBundle IS S => (⟨p.proj,I • (show B from p.snd)⟩ :
      TangentBundle IS S)) := by
  intro p
  let s := p.proj
  let L : B →L[ℝ] B := (I • ContinuousLinearMap.id ℂ B).restrictScalars ℝ
  obtain ⟨hp,hv⟩ := Bundle.contMDiffAt_totalSpace_iff.mp
    (show ContMDiffAt TS TS ∞ (fun t : TangentBundle IS S => t) p from contMDiffAt_id)
  apply Bundle.contMDiffAt_totalSpace_iff.mpr
  refine ⟨hp,?_⟩
  have hc : ContMDiff IS IS ∞ L := L.contDiff.contMDiff
  apply (hc.contMDiffAt.comp p hv).congr_of_eventuallyEq
  have hn := hp.continuousAt.eventually ((chartAt B s).open_source.eventually_mem
    (mem_chart_source B s))
  filter_upwards [hn] with q hq
  change tangentCoordChange IS q.proj s q.proj (I • (show B from q.snd)) =
    I • tangentCoordChange IS q.proj s q.proj q.snd
  have hd : MDifferentiableAt JS JS (chartAt B s) q.proj :=
    ((contMDiffOn_chart (I := JS) (n := ∞) (x := s)).contMDiffAt
      ((chartAt B s).open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have he : (show B →L[ℝ] B from mfderiv IS IS (chartAt B s) q.proj) =
      (show B →L[ℂ] B from mfderiv JS JS (chartAt B s) q.proj).restrictScalars ℝ :=
    (mfderiv_real_of_holomorphic hd).mfderiv
  rw [mfderiv_chartAt_eq_tangentCoordChange hq] at he
  let T : B →L[ℂ] B := mfderiv JS JS (chartAt B s) q.proj
  let v : B := q.snd
  have hu (b : B) : tangentCoordChange IS q.proj s q.proj b = T b :=
    congrArg (fun M : B →L[ℝ] B => M b) he
  exact (hu (I • v)).trans ((map_smul T I v).trans
    (congrArg (fun b : B => I • b) (hu v).symm))

def Presented.parts (D : Presented K Γ U) (i : ι) (s : S) (b : B) :=
  (split K.space K.direct).symm (D.atlas.coeff i s b)

theorem Presented.twice (D : Presented K Γ U) (i : ι) (s : S) (b : B) :
    D.atlas.realCoefficient K.direct i s b = (2 : ℝ) • (D.parts i s b).1.val := by
  unfold parts FullUnitaryAtlas.realCoefficient
  obtain ⟨⟨p,q⟩,he⟩ := (split K.space K.direct).surjective (D.atlas.coeff i s b)
  rw [← he,conjugate_split,LinearEquiv.symm_apply_apply]
  change (p.val + I • (-q.val)) + (p.val + I • q.val) = (2 : ℝ) • p.val
  rw [smul_neg,two_smul]
  abel

theorem Presented.parts_rotate (D : Presented K Γ U) (i : ι) (s : S) (b : B) :
    (D.parts i s (I • b)).1 = (D.parts i s b).2 := by
  unfold parts
  obtain ⟨⟨p,q⟩,he⟩ := (split K.space K.direct).surjective (D.atlas.coeff i s b)
  have h : D.atlas.coeff i s (I • b) = split K.space K.direct (q,-p) := by
    apply Subtype.ext
    rw [D.atlas.coeff_smul,← he,Complex.star_def,Complex.conj_I]
    change (-I) • (p.val + I • q.val) = q.val + I • (-p.val)
    rw [smul_add,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul,smul_neg,neg_smul,add_comm]
  rw [h,← he,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

/-- Joint smoothness of both components of B = v + i w in the
real direct sum. This is the convention in the revised Proposition 4.12. -/
def Presented.SplitSmooth (D : Presented K Γ U) : Prop :=
  ∀ i, let A := {t : TangentBundle IS S × Y | (t.1.proj,t.2) ∈ (D.atlas.frame i).map.target}
       (ContMDiffOn IA TY ∞
        (fun t : TangentBundle IS S × Y =>
          (⟨t.2,(D.parts i t.1.proj t.1.snd).1.val t.2⟩ : TangentBundle IY Y)) A) ∧
       (ContMDiffOn IA TY ∞
        (fun t : TangentBundle IS S × Y =>
          (⟨t.2,(D.parts i t.1.proj t.1.snd).2.val t.2⟩ : TangentBundle IY Y)) A)

private theorem scaleSmooth {a : TangentBundle IS S × Y → V}
    {s : Set (TangentBundle IS S × Y)}
    (h : ContMDiffOn IA TY ∞
      (fun t : TangentBundle IS S × Y => (⟨t.2,a t⟩ : TangentBundle IY Y)) s)
    (c : ℝ) :
    ContMDiffOn IA TY ∞
      (fun t : TangentBundle IS S × Y => (⟨t.2,c • a t⟩ : TangentBundle IY Y)) s := by
  intro p hp
  apply Bundle.contMDiffWithinAt_totalSpace_iff.mpr
  obtain ⟨hb,hv⟩ := Bundle.contMDiffWithinAt_totalSpace_iff.mp (h p hp)
  refine ⟨hb,?_⟩
  have hc : ContMDiffWithinAt IA 𝓘(ℝ,ℝ) ∞ (fun _ => c) s p := contMDiffWithinAt_const
  apply (hc.smul hv).congr_of_eventuallyEq
  filter_upwards with t
  exact map_smul (tangentCoordChange IY t.2 p.2 t.2) c (a t)
  exact map_smul (tangentCoordChange IY p.2 p.2 p.2) c (a p)

theorem Presented.split_iff (D : Presented K Γ U) : D.SplitSmooth ↔ D.Regular := by
  constructor
  · intro h i
    have hv := scaleSmooth (h i).1 2
    apply hv.congr
    intro t ht
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (congrFun (D.twice i t.1.proj t.1.snd) t.2))
  · intro h i
    let A := {t : TangentBundle IS S × Y | (t.1.proj,t.2) ∈ (D.atlas.frame i).map.target}
    have hv : ContMDiffOn IA TY ∞
        (fun t : TangentBundle IS S × Y =>
          (⟨t.2,(D.parts i t.1.proj t.1.snd).1.val t.2⟩ : TangentBundle IY Y)) A := by
      have h2 := scaleSmooth (h i) ((2 : ℝ)⁻¹)
      apply h2.congr
      intro t ht
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      let b : B := t.1.snd
      change (D.parts i t.1.proj b).1.val t.2 =
        (2 : ℝ)⁻¹ • D.atlas.realCoefficient K.direct i t.1.proj b t.2
      rw [D.twice,Pi.smul_apply,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
    refine ⟨hv,?_⟩
    let rot : TangentBundle IS S × Y → TangentBundle IS S × Y := fun t =>
      (⟨t.1.proj,I • (show B from t.1.snd)⟩,t.2)
    have hr : ContMDiff IA IA ∞ rot :=
      (tangentI.comp contMDiff_fst).prodMk contMDiff_snd
    have hh : MapsTo rot A A := fun _ ht => ht
    have hw := hv.comp hr.contMDiffOn hh
    apply hw.congr
    intro t ht
    exact Bundle.TotalSpace.ext rfl (heq_of_eq
      (congrArg (fun a : K.space => a.val t.2) (D.parts_rotate i t.1.proj t.1.snd).symm))

end ComplexFiberBundle.Geometry.ChernConnections.Canonical
end


noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Canonical

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {X S Y E B V : Type u} {ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [T2Space X] [SecondCountableTopology X]
  [T2Space S] [SecondCountableTopology S]
  [T2Space Y] [SecondCountableTopology Y]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
  [IsManifold 𝓘(ℂ,V) ∞ Y] [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {f : X → S} {m : KahlerMetric V Y}
  {P : UnitaryCharts (E := E) (B := B) f m}
  {K : Symmetries m} {Γ : X → Set (E × E)}

local notation "IX" => 𝓘(ℝ,E)
local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TP" => (ModelWithCorners.tangent IP)
local notation "IA" => (ModelWithCorners.prod TS IY)
local notation "TY" => (ModelWithCorners.tangent IY)


variable {U : {u : UnitaryAtlas P ι // KCompatible K u}}
  {W : {w : UnitaryAtlas P κ // KCompatible K w}}

local notation "JY" => 𝓘(ℂ,V)

open Complex ComplexConnections

private theorem realSmul {F : Type*} [AddCommGroup F] [Module ℝ F]
    [Module ℂ F] [IsScalarTower ℝ ℂ F] (r : ℝ) (v : F) : (r : ℂ) • v = r • v := by
  rw [show (r : ℂ) = r • (1:ℂ) by simp,smul_assoc,one_smul]

private theorem conjDecomp {F : Type*} [AddCommGroup F] [Module ℝ F]
    [Module ℂ F] [IsScalarTower ℝ ℂ F] (c : ℂ) (v : F) :
    (star c) • v = c.re • v - c.im • (I • v) := by
  have h : star c = (c.re : ℂ) - (c.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [h,sub_smul,mul_smul,realSmul,realSmul]

private theorem mulDecomp {F : Type*} [AddCommGroup F] [Module ℝ F]
    [Module ℂ F] [IsScalarTower ℝ ℂ F] (c : ℂ) (v : F) :
    c • v = c.re • v + c.im • (I • v) := by
  conv => lhs; rw [← Complex.re_add_im c,add_smul,mul_smul,realSmul,realSmul]

private def antiShift (L : B →ₗ[ℝ] (Y → V)) : Conj B →ₗ[ℂ] (Y → V) where
  toFun c := (1/2:ℝ) • L (ofConj c) + I • ((1/2:ℝ) • L (I • ofConj c))
  map_add' a b := by
    change (1/2:ℝ) • L (ofConj a + ofConj b) + I • ((1/2:ℝ) • L (I • (ofConj a + ofConj b))) = _
    simp only [smul_add,map_add]
    abel
  map_smul' c b := by
    rw [ofConj_smul,starRingEnd_apply,conjDecomp,smul_sub,smul_comm I c.re,
      smul_comm I c.im,smul_smul,I_mul_I,neg_one_smul]
    simp only [RingHom.id_apply,map_sub,map_smul,map_neg]
    rw [mulDecomp c]
    simp only [smul_add,smul_sub,smul_comm I (1/2:ℝ),smul_comm I c.re,smul_comm I c.im,
      smul_neg,smul_smul I I,I_mul_I,neg_one_smul]
    module

variable {A C : FullUnitaryFrame (E := E) (B := B) (V := V) (Y := Y) f} {s : S}

private def changed (T : CompatibleManifoldChange K.space A C s)
    (L : Conj B →ₗ[ℂ] (Y → V)) : Conj B →ₗ[ℂ] (Y → V) :=
  (manifoldFiberPushforward (T.fiber s)).comp L +
    antiShift (manifoldFiberRightLogDerivative T.fiber s)

private theorem changed_mem (T : CompatibleManifoldChange K.space A C s)
    (L : Conj B →ₗ[ℂ] (Y → V)) (hL : ∀ b, L b ∈ ComplexSpan K.space) (b : Conj B) :
    changed T L b ∈ ComplexSpan K.space := by
  exact (ComplexSpan K.space).add_mem
    ((spanPush (K := K.space) (manifoldFiberPushforward (V := V) (T.fiber s)) T.push_mem) ⟨L b,hL b⟩).property
    (chartShift01 K.direct
      ((manifoldFiberRightLogDerivative T.fiber s).codRestrict K.space T.log_mem)
      (ofConj b)).property

private theorem antiShift_eval (L : B →ₗ[ℝ] (Y → V)) (a b : B) (h : a + I • b = 0) :
    antiShift L (toConj (a - I • b)) = L a + I • L b := by
  have h1 : I • b = -a := eq_neg_of_add_eq_zero_right h
  have h2 : I • a = b := by
    rw [eq_neg_of_add_eq_zero_left h,smul_neg,smul_smul,I_mul_I,neg_one_smul,neg_neg]
  rw [h1,sub_neg_eq_add]
  change (1/2:ℝ) • L (a+a) + I • ((1/2:ℝ) • L (I • (a+a))) = _
  rw [smul_add,h2,map_add,map_add,← two_smul ℝ,← two_smul ℝ,smul_smul,smul_smul]
  norm_num

private theorem graphChange (T : CompatibleManifoldChange K.space A C s)
    (L : Conj B →ₗ[ℂ] (Y → V)) (hL : ∀ b, L b ∈ ComplexSpan K.space)
    (z : Y) (hs : MDifferentiableAt IP IY (fun p : S × Y => T.fiber p.1 p.2) (s,z))
    (hinj : Function.Injective
      (show (B × V) →L[ℝ] (B × V) from mfderiv IP IP
        (fun p : S × Y => (p.1,T.fiber p.1 p.2)) (s,z))) (u v : B × V) :
    let D : (B × V) →L[ℝ] (B × V) := mfderiv IP IP
      (fun p : S × Y => (p.1,T.fiber p.1 p.2)) (s,z)
    (u,v) ∈ productDolbeaultGraphAt (fun b => ⟨L (toConj b), hL _⟩) z ↔
      (D u,D v) ∈ productDolbeaultGraphAt
        (fun b => ⟨changed T L (toConj b),changed_mem T L hL _⟩) (T.fiber s z) := by
  let M : V →L[ℂ] V := mfderiv JY JY (T.fiber s) z
  let y := T.fiber s z
  let N : B →ₗ[ℝ] (Y → V) := manifoldFiberRightLogDerivative T.fiber s
  have ht := manifoldProduct_transition_mfderiv T.fiber s z hs (T.holomorphic z)
  have hi : Function.Injective M := by
    intro x y h
    have he : ((0 : B),x) = (0,y) := by
      apply hinj
      erw [ht,ht]
      exact Prod.ext rfl (congrArg (fun w : V => w + N 0 (T.fiber s z)) h)
    exact congrArg Prod.snd he
  obtain ⟨a,r⟩ := u
  obtain ⟨b,t⟩ := v
  dsimp only
  erw [ht,ht]
  change (a + I • b = 0 ∧ r + I • t = L (toConj (a - I • b)) z) ↔
    (a + I • b = 0 ∧ M r + N a y + I • (M t + N b y) =
      manifoldFiberPushforward (T.fiber s) (L (toConj (a - I • b))) (T.fiber s z) +
        antiShift N (toConj (a - I • b)) y)
  refine and_congr_right fun hb => ?_
  rw [antiShift_eval N a b hb,manifoldFiberPushforward_apply_image]
  change r + I • t = L (toConj (a - I • b)) z ↔
    M r + N a y + I • (M t + N b y) =
      M (L (toConj (a - I • b)) z) + (N a y + I • N b y)
  have he : M r + N a y + I • (M t + N b y) =
      M (r + I • t) + (N a y + I • N b y) := by
    rw [smul_add,map_add,map_smul]
    abel
  rw [he,add_left_inj,hi.eq_iff]

private theorem transferGraph {x : X} (ha : x ∈ A.map.source) (hc : x ∈ C.map.source)
    (T : CompatibleManifoldChange K.space A C (f x))
    (L : Conj B →ₗ[ℂ] (Y → V)) (hL : ∀ b, L b ∈ ComplexSpan K.space) (u v : E) :
    (mfderiv IX IP C.map x u,mfderiv IX IP C.map x v) ∈
      productDolbeaultGraphAt (fun b => ⟨L (toConj b),hL _⟩) (C.map x).2 ↔
    (mfderiv IX IP A.map x u,mfderiv IX IP A.map x v) ∈
      productDolbeaultGraphAt
        (fun b => ⟨changed T L (toConj b),changed_mem T L hL _⟩) (A.map x).2 := by
  let z := (C.map x).2
  have hp : C.map x = (f x,z) := Prod.ext (C.over x hc) rfl
  have hs : MDifferentiableAt IP IY (fun p : S × Y => T.fiber p.1 p.2) (f x,z) := by
    rw [← hp]
    exact mdifferentiableAt_snd.comp _ (T.product_differentiableAt ha hc)
  let d : (B × V) →L[ℝ] (B × V) := mfderiv IP IP
    (fun p : S × Y => (p.1,T.fiber p.1 p.2)) (f x,z)
  let M : E →L[ℝ] (B × V) := mfderiv IX IP C.map x
  let N : E →L[ℝ] (B × V) := mfderiv IX IP A.map x
  let R : (B × V) →L[ℝ] E := mfderiv IP IX C.map.symm (C.map x)
  let Q : (B × V) →L[ℝ] E := mfderiv IP IX A.map.symm (A.map x)
  have he (w : E) : d (M w) = N w := by
    have ht := T.deriv_comp ha hc w
    rw [hp] at ht
    exact ht
  have hr (w : B × V) : M (R w) = w := C.deriv_inverse_right hc w
  have hq (w : E) : Q (N w) = w := A.deriv_inverse_left ha w
  have hl (w : B × V) : M (Q (d w)) = w := by
    have ht : d w = N (R w) := (congrArg d (hr w).symm).trans (he (R w))
    rw [ht,hq,hr]
  have hi : Function.Injective d := fun a b h =>
    (hl a).symm.trans ((congrArg (fun w => M (Q w)) h).trans (hl b))
  have ht := graphChange T L hL z hs hi (M u) (M v)
  change _ ↔ (d (M u),d (M v)) ∈ _ at ht
  rw [he,he,← show (A.map x).2 = T.fiber (f x) z from T.agrees x ha hc] at ht
  exact ht

/-- For an equivalent atlas the given operator automatically admits
a presentation. Choose any covering chart at each base point and push
forward its coefficient, adding the (0,1) logarithmic derivative. -/
theorem Presented.represented (D : Presented K Γ U)
    (h : EquivalentKCompatibleAtlases K U W) : Nonempty (Presented K Γ W) := by
  classical
  have localOp (j : κ) (s : S) :
      ∃ (L : Conj B →ₗ[ℂ] (Y → V)) (hL : ∀ b, L b ∈ ComplexSpan K.space),
      ∀ x ∈ (W.val.frame j).val.map.source, f x = s → ∀ a b : E,
        (a,b) ∈ Γ x ↔
          (mfderiv IX IP (W.val.frame j).val.map x a,
            mfderiv IX IP (W.val.frame j).val.map x b) ∈
            productDolbeaultGraphAt (fun v => ⟨L (toConj v),hL _⟩)
              ((W.val.frame j).val.map x).2 := by
    by_cases hs : s ∈ (W.val.frame j).val.base
    · obtain ⟨i,hi⟩ := U.val.covers s
      let T := asCompatibleManifoldChange P (W.val.frame j) (U.val.frame i) K
        (h i j).2 ⟨hs,hi⟩
      refine ⟨changed T (D.operator i s),changed_mem T _ (D.span_mem i s),?_⟩
      intro x hx he a b
      subst s
      have hy : x ∈ (U.val.frame i).val.map.source :=
        ((U.val.frame i).val.source_iff _).mpr hi
      exact (D.represents i x hy a b).trans
        (transferGraph hx hy T (D.operator i (f x)) (D.span_mem i (f x)) a b)
    · refine ⟨0, fun _ => (ComplexSpan K.space).zero_mem,?_⟩
      intro x hx he
      exact False.elim (hs (he ▸ ((W.val.frame j).val.source_iff x).mp hx))
  choose L hL hrep using localOp
  exact ⟨⟨L,hL,fun j x hx => hrep j (f x) x hx rfl⟩⟩

end ComplexFiberBundle.Geometry.ChernConnections.Canonical
end


noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Definition411

namespace ComplexFiberBundle.Geometry.ChernConnections.Canonical

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u
variable {X S Y E B V : Type u} {ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  [T2Space X] [SecondCountableTopology X]
  [T2Space S] [SecondCountableTopology S]
  [T2Space Y] [SecondCountableTopology Y]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,B) ∞ S]
  [IsManifold 𝓘(ℂ,V) ∞ Y] [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {f : X → S} {m : KahlerMetric V Y}
  {P : UnitaryCharts (E := E) (B := B) f m}
  {K : Symmetries m} {Γ : X → Set (E × E)}

local notation "IX" => 𝓘(ℝ,E)
local notation "IS" => 𝓘(ℝ,B)
local notation "IY" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IS IY)
local notation "TS" => (ModelWithCorners.tangent IS)
local notation "TX" => (ModelWithCorners.tangent IX)
local notation "TP" => (ModelWithCorners.tangent IP)
local notation "IA" => (ModelWithCorners.prod TS IY)
local notation "TY" => (ModelWithCorners.tangent IY)


variable {U : {u : UnitaryAtlas P ι // KCompatible K u}}
  {W : {w : UnitaryAtlas P κ // KCompatible K w}}

local notation "JY" => 𝓘(ℂ,V)


/-- Joint smoothness of the real coefficient gives differentiability
in any holomorphic fibre chart, without a rank assumption on K. -/
def Presented.chartField (D : Presented K Γ U) (i : ι)
    (v : B → TangentBundle IS S) (e : FiberCoordinate V Y) (q : B × V) : V :=
  fieldIn e (D.atlas.realCoefficient K.direct i (v q.1).proj (v q.1).snd) q.2

theorem Presented.chartField_diff (D : Presented K Γ U) (h : D.Regular)
    (i : ι) (v : B → TangentBundle IS S) (e : FiberCoordinate V Y) (p : B × V)
    (hv : ContMDiffAt IS TS ∞ v p.1) (hz : p.2 ∈ e.map.target)
    (hp : (v p.1).proj ∈ (D.atlas.frame i).base) :
    DifferentiableAt ℝ (D.chartField i v e) p := by
  let Z := {t : TangentBundle IS S × Y | (t.1.proj,t.2) ∈ (D.atlas.frame i).map.target}
  have ho : IsOpen Z := (D.atlas.frame i).map.open_target.preimage
    (((FiberBundle.continuous_proj B (TangentSpace IS)).comp continuous_fst).prodMk continuous_snd)
  let t : B × V → TangentBundle IS S × Y := fun q => (v q.1,e.map.symm q.2)
  let R : TangentBundle IS S × Y → TangentBundle IY Y := fun r =>
    ⟨r.2,D.atlas.realCoefficient K.direct i r.1.proj r.1.snd r.2⟩
  have hp' : t p ∈ Z := ((D.atlas.frame i).target_iff _).mpr hp
  have hfst : ContMDiffAt 𝓘(ℝ,B × V) IS ∞ Prod.fst p := contDiff_fst.contMDiff p
  have hsnd : ContMDiffAt 𝓘(ℝ,B × V) IY ∞ Prod.snd p := contDiff_snd.contMDiff p
  have ht : ContMDiffAt 𝓘(ℝ,B × V) IA ∞ t p :=
    (hv.comp p hfst).prodMk ((e.inverse_smooth _ hz).comp p hsnd)
  have hr : ContMDiffAt IA TY ∞ R (t p) := (h i).contMDiffAt (ho.mem_nhds hp')
  have hd : ContMDiffAt TY TY ∞ (tangentMap IY IY e.map) (R (t p)) :=
    (e.smooth _ (e.map.map_target hz)).contMDiffAt_tangentMap (by simp)
  have hg := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) V IY).contMDiffAt.comp p
    (hd.comp p (hr.comp p ht))
  exact (contMDiffAt_iff_contDiffAt.mp hg).differentiableAt (by simp)

private theorem diffByEvaluation {L T : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (F : L → L →L[ℝ] T) (z : L)
    (h : ∀ w, DifferentiableAt ℝ (fun x => F x w) z) :
    DifferentiableAt ℝ F z := by
  classical
  let b := Module.finBasis ℝ L
  let c := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let P := fun i => ContinuousLinearMap.smulRightL ℝ L T (c i)
  have rep : F = fun x => ∑ i, P i (F x (b i)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro w
    have he := congrArg (fun v => F x v) (b.sum_repr w)
    simp only [map_sum,map_smul] at he
    change F x w = (ContinuousLinearMap.apply ℝ T w) (∑ i, P i (F x (b i)))
    rw [map_sum]
    exact he.symm
  rw [rep]
  exact DifferentiableAt.fun_sum fun i _ => (P i).differentiableAt.comp z (h (b i))

/-- Coordinate tensor with J inserted in the first slot for the Kähler
form and with the identity there for the Riemannian metric. -/
def fiberTensor (m : KahlerMetric V Y) (e : FiberCoordinate V Y)
    (J : V →L[ℝ] V) (z : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  let L : V →L[ℝ] V := mfderiv IY IY e.map.symm z
  (((m.tensor (e.map.symm z)).comp (L.comp J)).flip.comp L).flip

omit [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℂ,V) ∞ Y]
  [IsManifold 𝓘(ℝ,V) ∞ Y] in
theorem fiberTensor_diff (m : KahlerMetric V Y) (e : FiberCoordinate V Y)
    (J : V →L[ℝ] V) (z : V) (hz : z ∈ e.map.target) :
    DifferentiableAt ℝ (fiberTensor m e J) z := by
  let _ : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  apply diffByEvaluation
  intro u
  apply diffByEvaluation
  intro w
  exact ((m.smooth e (J u) w).contDiffAt (e.map.open_target.mem_nhds hz)).differentiableAt
    (by simp)

omit [NormedSpace ℂ B] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ B]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V] in
/-- Lie derivative on actual product coordinates. The base field and
the two vertical test fields may all vary. -/
private theorem liftLie {A : B × V → V} {p : B × V}
    (hA : DifferentiableAt ℝ A p) (b : B → B) (hb : DifferentiableAt ℝ b p.1)
    (U W : B × V → V) (hU : DifferentiableAt ℝ U p) (hW : DifferentiableAt ℝ W p)
    (T : V → V →L[ℝ] V →L[ℝ] ℝ) (hT : DifferentiableAt ℝ T p.2)
    (hs : ∀ u w, UnitaryProduct.lieDerivative T (fun z => A (p.1,z)) p.2 u w = 0) :
    UnitaryProduct.lieDerivativeOnVerticalFields T (fun q => (b q.1,A q)) U W p = 0 := by
  have hB : DifferentiableAt ℝ (fun q : B × V => b q.1) p := hb.comp p differentiableAt_fst
  have hd := (hB.hasFDerivAt.prodMk hA.hasFDerivAt).fderiv
  have hc := ((hasFDerivAt_const (𝕜 := ℝ) (b p.1) p).prodMk hA.hasFDerivAt).fderiv
  have he (w : V) :
      (fderiv ℝ (fun q : B × V => (b q.1,A q)) p (0,w)).2 =
      (fderiv ℝ (fun q : B × V => (b p.1,A q)) p (0,w)).2 := by
    rw [hd,hc]
    rfl
  refine (UnitaryProduct.lieDerivativeOnVerticalFields_eq
    (H := fun q => (b q.1,A q)) (H' := fun q => (b p.1,A q)) hT hU hW rfl he).trans ?_
  exact UnitaryProduct.preserves_of_vertical_symmetry hA
    (fun u w => (hT.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const w))
    hs (b p.1) (U p) (W p)

/-- In every unitary frame the real Chern lift preserves both tensors
on arbitrary vertical fields. Here v is the tangent field along a base
parametrization and b is its coordinate expression. The identity holds
even for independent choices of their base components, since the
fibre tensor is independent of the base. -/
theorem IsChern.preservesOnVerticalFields
    {D : Presented K Γ U} {H : X → B → E} (hh : IsChern D H)
    (i : ι) (v : B → TangentBundle IS S) (e : FiberCoordinate V Y) (p : B × V)
    (hv : ContMDiffAt IS TS ∞ v p.1) (hz : p.2 ∈ e.map.target)
    (hp : (v p.1).proj ∈ (D.atlas.frame i).base)
    (b : B → B) (hb : DifferentiableAt ℝ b p.1)
    (L N : B × V → V) (hL : DifferentiableAt ℝ L p) (hN : DifferentiableAt ℝ N p) :
    let Z := fun q : B × V => (b q.1,D.chartField i v e q)
    UnitaryProduct.lieDerivativeOnVerticalFields
      (fiberTensor m e (ContinuousLinearMap.id ℝ V)) Z L N p = 0 ∧
    UnitaryProduct.lieDerivativeOnVerticalFields
      (fiberTensor m e ((Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ))
      Z L N p = 0 := by
  have hreg : D.Regular := D.necessary (by rw [← hh.identified]; exact hh.smooth)
  have hA := D.chartField_diff hreg i v e p hv hz hp
  obtain ⟨_,_,hg,hω⟩ := hh.unitary i (v p.1).proj (v p.1).snd
  constructor
  · apply liftLie hA b hb L N hL hN _ (fiberTensor_diff m e _ _ hz)
    intro u w
    unfold UnitaryProduct.lieDerivative VectorField.lieBracket
    simp only [fderiv_const_apply, zero_apply, zero_sub,
      map_neg, neg_apply, sub_neg_eq_add]
    exact hg e p.2 hz u w
  · apply liftLie hA b hb L N hL hN _ (fiberTensor_diff m e _ _ hz)
    intro u w
    unfold UnitaryProduct.lieDerivative VectorField.lieBracket
    simp only [fderiv_const_apply, zero_apply, zero_sub,
      map_neg, neg_apply, sub_neg_eq_add]
    exact hω e p.2 hz u w

/-- Li–Sheng, Proposition 4.12, with sharp regularity.
The Chern formula yields a unique smooth lift precisely for jointly
smooth direct-sum components. It then works in every equivalent unitary
atlas. The transformed operator is constructed on the second atlas
without extra membership or smoothness hypotheses. For ordinary jointly smooth evaluation, the direct-sum
hypothesis follows in finite rank and, in particular, on a connected
model fibre or one having finitely many components. -/
theorem uniquenessOfChernConnection (D : Presented K Γ U) :
    (D.SplitSmooth ↔ ∃! H, IsChern D H) ∧
    (∀ (W : {w : UnitaryAtlas P κ // KCompatible K w}), EquivalentKCompatibleAtlases K U W →
      Nonempty (Presented K Γ W) ∧
        ∀ (D' : Presented K Γ W) (H : X → B → E), IsChern D H ↔ IsChern D' H) ∧
    ((∀ i, D.atlas.OperatorSmooth i) →
      (FiniteDimensional ℝ K.space ∨ ConnectedSpace Y ∨
        ∃ s : Finset Y, ∀ y, ∃ x ∈ s, y ∈ connectedComponent x) →
      ∃! H, IsChern D H) := by
  refine ⟨D.split_iff.trans D.regular_iff,fun _ h => ⟨D.represented h,fun D' => D.change D' h⟩,?_⟩
  intro hs hf
  have hK : FiniteDimensional ℝ K.space := by
    rcases hf with h|h|⟨s,h⟩
    · exact h
    · exact finiteOfConnected K
    · exact finiteOfRepresentatives K s h
  exact D.regular_iff.mp (D.regularOfFinite hs)

end ComplexFiberBundle.Geometry.ChernConnections.Canonical
end
