import NonlinearBKNMorphism.Geometry.Mabuchi.PullbackVariation
import NonlinearBKNMorphism.Geometry.Mabuchi.NormalizedHolomorphicVariationPotential

/-! Differentiate the inverse action on the manifold before taking the pullback
of the Kähler form. The resulting real holomorphic vector field depends
real-linearly on the Lie algebra element. Its normalized potential is therefore
linear as well, with independent normalization on the connected components. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
namespace ComplexFiberBundle.Geometry.Mabuchi.Orbit.HolAction

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

section Calculus

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma lineD (z v : V) : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z

private lemma chainD {f : V → W} {x v : V} {c : ℝ → V}
    (hf : DifferentiableAt ℝ f x) (hc : HasDerivAt c v 0) (h0 : c 0 = x) :
    HasDerivAt (fun t => f (c t)) (fderiv ℝ f x v) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f x) (c 0) := by rw [h0]; exact hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 hc

private lemma appD {A : ℝ → V →L[ℝ] W} {B : V →L[ℝ] W}
    {u : ℝ → V} {v : V} (h : HasDerivAt A B 0) (hu : HasDerivAt u v 0) :
    HasDerivAt (fun t => A t (u t)) (B (u 0) + A 0 v) 0 := by
  simpa only [add_comm] using h.clm_apply hu

private lemma fixedD {A : ℝ → V →L[ℝ] W} {B : V →L[ℝ] W}
    (h : HasDerivAt A B 0) (v : V) : HasDerivAt (fun t => A t v) (B v) 0 := by
  simpa only [map_zero,add_zero] using appD h (hasDerivAt_const (0 : ℝ) v)

private lemma alongD {f : V → W} {x : V} (hf : DifferentiableAt ℝ f x) (v : V) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 :=
  chainD (f := f) (x := x) (v := v) (c := fun t : ℝ => x+t • v)
    hf (lineD x v) (by simp only [zero_smul,add_zero])

end Calculus

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma orbitLineD (X : E) (z : Coord n) :
    HasDerivAt (fun t : ℝ => (t • X,z)) (X,0) 0 := by
  have hx : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const X
  exact LieChart.pair_speed hx (hasDerivAt_const (0 : ℝ) z)

private lemma orbitLineT (X : E) (z : Coord n) :
    Tendsto (fun t : ℝ => (t • X,z)) (𝓝 0) (𝓝 (0,z)) := by
  simpa only [ContinuousAt,zero_smul] using (orbitLineD X z).continuousAt

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
variable {P : LieChart G E}
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
    [IsManifold 𝓘(ℂ, Coord n) (↑(⊤ : ℕ∞)) Y]

variable (A : HolAction P n Y) {Ω : Forms n Y}

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
private lemma baseD (X : E) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    HasDerivAt (fun t : ℝ => A.coord c (t • X,z)) (A.field c X z) 0 :=
  chainD (f := A.coord c) (x := (0,z)) ((A.regular c z hz).1.differentiableAt
    (by simp)) (orbitLineD X z) (by simp)

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
private lemma fieldSmooth (X : E) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (A.field c X) z := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ (A.coord c)) (0,z) :=
    (A.regular c z hz).1.fderiv_right (by simp)
  have hv : ContDiffAt ℝ ∞ (fun p => fderiv ℝ (A.coord c) p (X,0)) (0,z) :=
    h.clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (fun y : Coord n => ((0 : E),y)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  exact hv.comp z hs

private lemma spatialAtZero (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (v : Coord n) : fderiv ℝ (A.coord c) (0,z) (0,v) = v := by
  have hv : HasDerivAt (fun t : ℝ => ((0 : E),z+t • v)) (0,v) 0 :=
    LieChart.pair_speed (hasDerivAt_const (0 : ℝ) (0 : E)) (lineD z v)
  have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    simpa only [ContinuousAt,zero_smul,add_zero] using (lineD z v).continuousAt
  have h := chainD (f := A.coord c) ((A.regular c z hz).1.differentiableAt
    (by simp)) hv (by simp)
  apply h.unique
  refine (lineD z v).congr_of_eventuallyEq ?_
  filter_upwards [ht (c.openDom.mem_nhds hz)] with t ht'
  exact A.coord_zero c _ ht'

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
/-- Interchange the spatial and group derivatives of the inverse action. -/
private lemma spatialD (X : E) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (v : Coord n) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (A.coord c) (t • X,z) (0,v))
      (fderiv ℝ (A.field c X) z v) 0 := by
  have hf : ContDiffAt ℝ ∞ (A.coord c) (0,z) := (A.regular c z hz).1
  have hfd : DifferentiableAt ℝ (fderiv ℝ (A.coord c)) (0,z) :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ (A.coord c)) (0,z) from
      hf.fderiv_right (by simp)).differentiableAt (by simp)
  have hv : HasDerivAt (fun t : ℝ => ((0 : E),z+t • v)) (0,v) 0 :=
    LieChart.pair_speed (hasDerivAt_const (0 : ℝ) (0 : E)) (lineD z v)
  have hw : HasDerivAt (fun t : ℝ => A.field c X (z+t • v))
      (fderiv ℝ (fderiv ℝ (A.coord c)) (0,z) (0,v) (X,0)) 0 :=
    fixedD (chainD hfd hv (by simp)) (X,0)
  have h := fixedD (chainD hfd (orbitLineD X z) (by simp)) (0,v)
  rw [hf.isSymmSndFDerivAt (by simp) (X,0) (0,v),
    hw.unique (alongD ((A.fieldSmooth X c z hz).differentiableAt (by simp)) v)] at h
  exact h

private lemma nearAction (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    ∀ᶠ p in 𝓝 ((0 : E),z), p.2 ∈ c.dom ∧
      (A.back (P.e.symm p.1)).e (c.param p.2) ∈ c.param '' c.dom := by
  have hfst : Tendsto Prod.fst (𝓝 ((0 : E),z)) (𝓝 0) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 ((0 : E),z)) (𝓝 z) := continuousAt_snd
  have h₁ : ContinuousAt (fun p : E × Coord n => P.e.symm p.1) (0,z) :=
    Filter.Tendsto.comp (P.e.symm.continuousAt P.zero_mem) hfst
  have h₂ : ContinuousAt (fun p : E × Coord n => c.param p.2) (0,z) :=
    Filter.Tendsto.comp (c.hol z hz).continuousAt hsnd
  have hs : ContinuousAt (fun p : E × Coord n => (P.e.symm p.1,c.param p.2)) (0,z) :=
    h₁.prodMk h₂
  have hact : ContinuousAt (fun p : E × Coord n =>
      (A.back (P.e.symm p.1)).e (c.param p.2)) (0,z) := A.joint.continuousAt.comp hs
  have hm : (A.back (P.e.symm 0)).e (c.param z) ∈ c.param '' c.dom := by
    rw [P.symm_zero,A.one]
    exact ⟨z,hz,rfl⟩
  have hdom : ∀ᶠ p in 𝓝 ((0 : E),z), p.2 ∈ c.dom :=
    hsnd (c.openDom.mem_nhds hz)
  exact hdom.and (hact (c.openImage.mem_nhds hm))

private lemma fieldTransition (X : E) (c d : Patch n Y)
    (z : Coord n) (g : Coord n → Coord n) (hz : z ∈ c.dom) (hd : g z ∈ d.dom)
    (hg : DifferentiableAt ℂ g z) (he : ∀ᶠ x in 𝓝 z, c.param x = d.param (g x)) :
    fderiv ℝ g z (A.field c X z) = A.field d X (g z) := by
  have h := A.baseD X c z hz
  have h0 : A.coord c ((0 : ℝ) • X,z) = z := by
    rw [zero_smul,A.coord_zero c z hz]
  have ht : Tendsto (fun t : ℝ => A.coord c (t • X,z)) (𝓝 0) (𝓝 z) := by
    simpa only [ContinuousAt,h0] using h.continuousAt
  apply (chainD (hg.restrictScalars ℝ) h h0).unique
  refine (A.baseD X d (g z) hd).congr_of_eventuallyEq ?_
  filter_upwards [(orbitLineT X z).eventually (A.nearAction c z hz), ht.eventually he,
    ht (hg.continuousAt (d.openDom.mem_nhds hd))] with t him he' hd'
  have hrec : c.param (A.coord c (t • X,z)) =
      (A.back (P.e.symm (t • X))).e (c.param z) := (recover_image c him.2).2.1
  change g (A.coord c (t • X,z)) =
    recover d ((A.back (P.e.symm (t • X))).e (d.param (g z)))
  change c.param (A.coord c (t • X,z)) = d.param (g (A.coord c (t • X,z))) at he'
  rw [← he.self_of_nhds,← hrec,he']
  exact (recover_spec d _ hd').1.symm

/-- Spatial complex linearity holds for all nearby action parameters, so
differentiating it gives the infinitesimal holomorphicity identity. -/
private lemma spatialComplex (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    ∀ᶠ p in 𝓝 ((0 : E),z), ∀ v : Coord n,
      fderiv ℝ (A.coord c) p (0,Complex.I • v) =
        Complex.I • fderiv ℝ (A.coord c) p (0,v) := by
  have h1 : ContDiffAt ℝ 1 (A.coord c) (0,z) := (A.regular c z hz).1.of_le (by simp)
  have hnear : ∀ᶠ p in 𝓝 ((0 : E),z), ContDiffAt ℝ 1 (A.coord c) p := by
    apply h1.eventually; simp
  filter_upwards [hnear,A.nearAction c z hz] with p hp hpm
  obtain ⟨hp',him⟩ := hpm
  let d := move (A.back (P.e.symm p.1)) c
  have ht := transition d c p.2 hp' him
  have hd := hp.differentiableAt (by simp)
  have he (w : Coord n) : fderiv ℝ (recover c ∘ d.param) p.2 w =
      fderiv ℝ (A.coord c) p (0,w) := by
    have hconst : HasFDerivAt (fun _ : Coord n => p.1) (0 : Coord n →L[ℝ] E) p.2 :=
      by apply hasFDerivAt_const
    have hid : HasFDerivAt (fun x : Coord n => x) (ContinuousLinearMap.id ℝ (Coord n)) p.2 :=
      by apply hasFDerivAt_id
    exact DFunLike.congr_fun (hd.hasFDerivAt.comp p.2 (hconst.prodMk hid)).fderiv w
  intro v
  rw [← he,← he,(ht.2.1.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (recover c ∘ d.param) p.2) Complex.I v

private lemma fieldComplex (X : E) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom)
    (v : Coord n) :
    fderiv ℝ (A.field c X) z (Complex.I • v) =
      Complex.I • fderiv ℝ (A.field c X) z v := by
  let J := (Complex.I • ContinuousLinearMap.id ℂ (Coord n)).restrictScalars ℝ
  have h := J.hasFDerivAt.comp_hasDerivAt 0 (A.spatialD X c z hz v)
  apply (A.spatialD X c z hz (Complex.I • v)).unique
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(orbitLineT X z).eventually (A.spatialComplex c z hz)] with t ht
  exact ht v

private lemma extendedField (X : E) :
    (fun c : Patch n Y => c.dom.indicator (A.field c X)) ∈ holomorphicFields n Y := by
  classical
  have he (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
      c.dom.indicator (A.field c X) =ᶠ[𝓝 z] A.field c X := by
    filter_upwards [c.openDom.mem_nhds hz] with y hy
    exact indicator_of_mem hy _
  have hs (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
      ContDiffAt ℝ ∞ (c.dom.indicator (A.field c X)) z :=
    (A.fieldSmooth X c z hz).congr_of_eventuallyEq (he c z hz)
  refine ⟨⟨?_,fun c z hz => (hs c z hz).continuousAt.continuousWithinAt,
    fun c z hz => indicator_of_notMem hz _⟩,?_⟩
  · intro c d z g hz hd hg h
    simp only [indicator_of_mem hz,indicator_of_mem hd]
    exact A.fieldTransition X c d z g hz hd hg h
  · intro c z hz
    refine ⟨hs c z hz,?_⟩
    intro v
    rw [(he c z hz).fderiv_eq]
    exact A.fieldComplex X c z hz v

/-- Velocity fields of the inverse action, extended by zero off each patch. -/
def infinitesimalField : E →ₗ[ℝ] holomorphicFields n Y where
  toFun X := ⟨_,A.extendedField X⟩
  map_add' X W := by
    apply Subtype.ext
    funext c z
    change c.dom.indicator (A.field c (X+W)) z =
      c.dom.indicator (A.field c X) z + c.dom.indicator (A.field c W) z
    by_cases hz : z ∈ c.dom
    · simp only [indicator_of_mem hz,field]
      rw [show (X+W,(0 : Coord n)) = (X,0) + (W,0) by simp,map_add]
    · simp only [indicator_of_notMem hz,add_zero]
  map_smul' r X := by
    apply Subtype.ext
    funext c z
    change c.dom.indicator (A.field c (r • X)) z =
      r • c.dom.indicator (A.field c X) z
    by_cases hz : z ∈ c.dom
    · simp only [indicator_of_mem hz,field]
      rw [show (r • X,(0 : Coord n)) = r • (X,(0 : Coord n)) by simp,map_smul]
    · simp only [indicator_of_notMem hz,smul_zero]

lemma infinitesimalField_eq (X : E) (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) :
    (A.infinitesimalField X).val c z = A.field c X z := indicator_of_mem hz _

/-- The coefficient derivative of the inverse pullback is the Lie derivative
along the velocity of the same inverse action. -/
lemma lieTwo_eq_dF (h : Kahler Ω) (X : E) (c : Patch n Y) (z : Coord n)
    (hz : z ∈ c.dom) (a b : Coord n) :
    lieTwo (Ω c) ((A.infinitesimalField X).val c) z a b = A.dF Ω X c z a b := by
  have he : (A.infinitesimalField X).val c =ᶠ[𝓝 z] A.field c X := by
    filter_upwards [c.openDom.mem_nhds hz] with y hy
    exact A.infinitesimalField_eq X c y hy
  rw [lie_formula h (A.infinitesimalField X) c z hz a b]
  refine (lie_coefficients h (A.infinitesimalField X) c z hz a b).trans ?_
  rw [he.eq_of_nhds,he.fderiv_eq]
  have ha := ((h.1 c).1.contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
  have hbase0 : A.coord c ((0 : ℝ) • X,z) = z := by
    rw [zero_smul,A.coord_zero c z hz]
  have hpath := chainD (f := Ω c) (x := z) (v := A.field c X z)
    (c := fun t : ℝ => A.coord c (t • X,z)) ha (A.baseD X c z hz) hbase0
  have hleft := appD (V := Coord n) (W := Coord n →L[ℝ] ℝ) hpath (A.spatialD X c z hz a)
  have hboth := appD (V := Coord n) (W := ℝ) hleft (A.spatialD X c z hz b)
  simp only [zero_smul,A.coord_zero c z hz,A.spatialAtZero c z hz,
    add_apply] at hboth
  symm
  apply (A.orbit_derivative h (P.line X) c z a b).unique
  refine hboth.congr_of_eventuallyEq ?_
  exact (orbitLineT X z).eventually (A.coefficient_germ h c z hz a b)

/-- Real-linear normalized smooth potentials for all infinitesimal directions
of the holomorphic group action. No connectedness or choice of real form is
needed. -/
theorem orbitPotentials (h : Kahler Ω) :
    ∃ L : E →ₗ[ℝ] smoothFunctions n Y,
      (∀ X (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
        ddc (L X).val c z a b = A.dF Ω X c z a b) ∧
      ∀ X x, (∫ y in connectedComponent x, (L X).val y ∂kahlerVolume Ω) = 0 := by
  obtain ⟨N,hN⟩ := normalizedHolomorphicVariationPotential h
  refine ⟨N.comp A.infinitesimalField,?_,fun X => (hN (A.infinitesimalField X)).2⟩
  intro X c z hz a b
  exact ((hN (A.infinitesimalField X)).1 c z hz a b).trans (A.lieTwo_eq_dF h X c z hz a b)

end ComplexFiberBundle.Geometry.Mabuchi.Orbit.HolAction
end
