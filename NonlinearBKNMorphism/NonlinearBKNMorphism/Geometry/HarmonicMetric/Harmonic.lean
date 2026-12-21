module

public import NonlinearBKNMorphism.Geometry.HarmonicMetric.Curvature

/-!
# Linearization along a Higgs–flat section, in adapted coordinates

The section is `z = 0`; the identification of its vertical tangent with E
is unitary at every base point of the chart. The metric on the rest of each
fiber may vary. All regularity and vanishing assumptions are local. We do
not assume an integrable linearized Higgs field or a flat linear connection.

Here the smooth horizontal lift has coefficient H. The linearized Chern
connection matrix is -∂zH and the Higgs matrix is ∂zT. The flat lift
H + T + U induces the matrix -∂zH - ∂zT - ∂zU. Passing to the metric dual
gives the connection with both plus signs in Theorem `thm:hE_harmonic`.
-/

@[expose] public section
noncomputable section

open Filter ContinuousLinearMap
open scoped Topology InnerProduct ComplexConjugate

namespace NonlinearBKNMorphism.HarmonicMetric

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def part01 (H : FieldForm B E) : FieldForm B E :=
  fun v => (2:ℂ)⁻¹ • (H v + Complex.I • H (Complex.I • v))

def matrix01 (A : EndForm B E) : EndForm B E :=
  fun v s => (2:ℂ)⁻¹ • (A v s + Complex.I • A (Complex.I • v) s)

lemma part01_regular {H : FieldForm B E} {s : B} (hH : ∀ v, Regular (H v) s) (v : B) :
    Regular (part01 H v) s :=
  ((hH v).add ((hH (Complex.I • v)).smul Complex.I)).smul _

/-- The (0,1) part of the induced connection is the linearization of
the given (0,1) lift. -/
lemma induced_dbar {H : FieldForm B E} {s : B} (hH : ∀ v, Regular (H v) s) (v : B) :
    matrix01 (-lin H) v s = (-lin (part01 H)) v s := by
  have hi := (hH (Complex.I • v)).smul Complex.I
  simp only [matrix01, Pi.neg_apply, lin, part01,
    ((hH v).add hi).jet_smul, (hH v).jet_add hi,
    (hH (Complex.I • v)).jet_smul, smul_neg, ← neg_add]

/-- The (0,1) and (1,0) components of a horizontal Higgs section
force both real-form constituents of the Higgs field to vanish. -/
lemma both_zero {H T U : FieldForm B E} {s : B}
    (hU : ∀ v, U (Complex.I • v) = -Complex.I • U v)
    (ht : ∀ v, T v (s,0) = 0) (hb : ∀ v, part01 H v (s,0) = 0)
    (hd : ∀ v, (H + T + U) v (s,0) = 0) (v : B) :
    H v (s,0) = 0 ∧ U v (s,0) = 0 := by
  have a (w : B) : H w (s,0) = - U w (s,0) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Pi.add_apply, ht w, add_zero] using hd w
  have b := hb v
  simp only [part01, Pi.smul_apply, Pi.add_apply, a, hU, neg_smul, neg_neg,
    smul_smul, Complex.I_mul_I, one_smul, ← neg_add] at b
  have c := (smul_eq_zero.mp b).resolve_left (inv_ne_zero (by norm_num))
  have d : (2:ℂ) • U v (s,0) = 0 := by
    rw [two_smul]
    exact neg_eq_zero.mp c
  have hu := (smul_eq_zero.mp d).resolve_left two_ne_zero
  exact ⟨by rw [a,hu,neg_zero],hu⟩

/-- The linearized coefficient of a real-linear horizontal lift is
real-linear in the base direction. -/
theorem connection_form (H : B →ₗ[ℝ] FieldCoeff B E) (s : B)
    (hr : ∀ v, Regular (H v) s) :
    IsLinearMap ℝ (fun v => (-lin H) v s) := by
  constructor
  · intro v w
    simp only [lin, Pi.neg_apply, map_add, (hr v).jet_add (hr w), neg_add]
  · intro c v
    have he : jet (c • H v) s = c • jet (H v) s :=
      fderiv_const_smul (hr v).hol.self_of_nhds c
    simp only [lin, Pi.neg_apply, map_smul, he, smul_neg]

/-- The induced Higgs coefficient has type (1,0). -/
theorem higgs_form (T : B →ₗ[ℂ] FieldCoeff B E) (s : B)
    (hr : ∀ v, Regular (T v) s) :
    IsLinearMap ℂ (fun v => lin T v s) := by
  constructor
  · intro v w
    simp only [lin, map_add, (hr v).jet_add (hr w)]
  · intro c v
    simp only [lin, map_smul, (hr v).jet_smul]

/-- Coordinates of the given lifts and the real metric. U denotes the
conjugate of T under the real-form convention, including its minus sign. -/
structure Chart (B E : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  H : B →ₗ[ℝ] FieldCoeff B E
  T : B →ₗ[ℂ] FieldCoeff B E
  U : B →ₗ⋆[ℂ] FieldCoeff B E
  g : B → E → E → E → ℝ

namespace Chart

variable (C : Chart B E)

def flatLift : FieldForm B E := C.H.toFun + C.T.toFun + C.U.toFun
def chern : EndForm B E := -lin C.H
def higgs : EndForm B E := lin C.T

/-- At each point of the section, the vertical metric is the specified
Hermitian metric and H preserves the fiberwise metric. The last condition
writes T, U in terms of a pair of holomorphic Killing fields. -/
structure AdaptedAt (s : B) : Prop where
  unitary : ∀ a b, C.g s 0 a b = (inner ℂ a b).re
  metric : ∀ v a b,
    fderiv ℝ (fun t => C.g t 0 a b) s v +
    metricLie (C.g s) (fiber (C.H v) s) 0 a b = 0
  hreg : ∀ v, Regular (C.H v) s
  treg : ∀ v, Regular (C.T v) s
  ureg : ∀ v, Regular (C.U v) s
  realForm : ∀ v, ∃ X Y : E → E,
    fiber (C.T v) s = theta X Y ∧ fiber (C.U v) s = thetaBar X Y ∧
    DifferentiableAt ℂ X 0 ∧ DifferentiableAt ℂ Y 0 ∧
    (∀ a b, metricLie (C.g s) X 0 a b = 0) ∧
    (∀ a b, metricLie (C.g s) Y 0 a b = 0)

/-- The hypotheses D''u = Du = 0 in section-centered coordinates. -/
structure HiggsFlatAt (s : B) : Prop where
  holomorphic : ∀ v, part01 C.H v (s,0) = 0
  higgs : ∀ v, C.T v (s,0) = 0
  flat : ∀ v, C.flatLift v (s,0) = 0

variable {C} {s : B}

lemma HiggsFlatAt.zeros (hu : C.HiggsFlatAt s) (v : B) :
    C.H v (s,0) = 0 ∧ C.U v (s,0) = 0 := by
  apply both_zero (H := C.H) (T := C.T) (U := C.U) _ hu.higgs hu.holomorphic hu.flat
  intro w
  rw [map_smulₛₗ]
  simp

lemma AdaptedAt.flatLift_regular (h : C.AdaptedAt s) (v : B) :
    Regular (C.flatLift v) s :=
  ((h.hreg v).add (h.treg v)).add (h.ureg v)

variable [CompleteSpace E]

/-- The connection with plus signs required by the harmonic bundle equation. -/
def associated (C : Chart B E) : EndForm B E :=
  fun v t => C.chern v t + C.higgs v t + (C.higgs v t)†

lemma linearized_adjoint (h : C.AdaptedAt s) (hu : C.HiggsFlatAt s) (v : B) :
    lin C.U v s = (C.higgs v s)† := by
  obtain ⟨X,Y,ht,hb,hx,hy,hkx,hky⟩ := h.realForm v
  unfold higgs lin jet
  rw [ht,hb]
  exact conj_adjoint h.unitary hx hy hkx hky (ht ▸ hu.higgs v) (hb ▸ (hu.zeros v).2)

lemma chern_skew (h : C.AdaptedAt s)
    (h0 : ∀ᶠ t in 𝓝 s, ∀ a b, C.g t 0 a b = (inner ℂ a b).re)
    (hu : C.HiggsFlatAt s) (v : B) :
    (C.chern v s)† = -C.chern v s := by
  have hk (a b : E) : metricLie (C.g s) (fiber (C.H v) s) 0 a b = 0 := by
    have hg : (fun t => C.g t 0 a b) =ᶠ[𝓝 s] fun _ => (inner ℂ a b).re :=
      h0.mono fun _ h' => h' a b
    have hm := h.metric v a b
    rw [hg.fderiv_eq] at hm
    simpa using hm
  have he := isotropy_skew h.unitary (h.hreg v).hol.self_of_nhds (hu.zeros v).1 hk
  simp only [chern, lin, jet, Pi.neg_apply, map_neg, he]

lemma connection_dual (h : C.AdaptedAt s)
    (h0 : ∀ᶠ t in 𝓝 s, ∀ a b, C.g t 0 a b = (inner ℂ a b).re)
    (hu : C.HiggsFlatAt s) (v : B) :
    C.associated v s = -((-lin C.flatLift) v s)† := by
  have hsk : (jet (C.H v) s)† = -jet (C.H v) s := by
    simpa only [chern, Pi.neg_apply, lin, map_neg, neg_inj] using chern_skew h h0 hu v
  have he : jet (C.U v) s = (jet (C.T v) s)† := linearized_adjoint h hu v
  change -jet (C.H v) s + jet (C.T v) s + (jet (C.T v) s)† =
    -(-jet (C.H v + C.T v + C.U v) s)†
  rw [((h.hreg v).add (h.treg v)).jet_add (h.ureg v), (h.hreg v).jet_add (h.treg v),
    he, map_neg, map_add, map_add, hsk, adjoint_adjoint]
  abel

lemma associated_diff (h : ∀ᶠ t in 𝓝 s, C.AdaptedAt t)
    (hu : ∀ᶠ t in 𝓝 s, C.HiggsFlatAt t) (v : B) (e : E) :
    DifferentiableAt ℝ (fun t => C.associated v t e) s := by
  have hs := h.self_of_nhds
  have d := (((hs.hreg v).jet_diff e).neg.add ((hs.treg v).jet_diff e)).add
    ((hs.ureg v).jet_diff e)
  apply d.congr_of_eventuallyEq
  filter_upwards [h, hu] with t ht hut
  rw [associated, ← linearized_adjoint ht hut v]
  simp only [chern, higgs, lin, Pi.neg_apply,
    add_apply, neg_apply, Pi.add_apply]

/-- In the local unitary frame, the linearized connection is metric, has
the induced Dolbeault operator and defines a harmonic bundle with Θ. -/
structure HarmonicAt (C : Chart B E) (s : B) : Prop where
  connectionLinear : IsLinearMap ℝ (fun v => C.chern v s)
  type10 : IsLinearMap ℂ (fun v => C.higgs v s)
  metric : ∀ v, (C.chern v s)† = -C.chern v s
  type01 : ∀ v, matrix01 C.chern v s = (-lin (part01 C.H)) v s
  higgs : LinearHiggsAt (-lin (part01 C.H)) C.higgs s
  adjoint : ∀ v, lin C.U v s = (C.higgs v s)†
  flat : ∀ v w e, matrixCurvature C.associated v w s e = 0

/-- Theorem `thm:hE_harmonic`, local form. The input curvature and
pseudocurvature are those of the *nonlinear* fields, as germs on the
fiber at the section. No compactness of the base is used. -/
theorem hE_harmonic (h : ∀ᶠ t in 𝓝 s, C.AdaptedAt t)
    (hu : ∀ᶠ t in 𝓝 s, C.HiggsFlatAt t)
    (hF : ∀ v w, ∀ᶠ z in 𝓝 (0:E), curvature C.flatLift v w (s,z) = 0)
    (hG : HiggsAt (part01 C.H) C.T s) :
    C.HarmonicAt s := by
  have hs := h.self_of_nhds
  have hus := hu.self_of_nhds
  have h0 := h.mono fun _ ht => ht.unitary
  refine ⟨connection_form C.H s hs.hreg, higgs_form C.T s hs.treg,
    chern_skew hs h0 hus, induced_dbar hs.hreg,
    higgs_linearization (part01_regular hs.hreg) hs.treg hus.holomorphic hus.higgs hG,
    linearized_adjoint hs hus, ?_⟩
  refine dual_flat (A := -lin C.flatLift) ?_ ?_ (associated_diff h hu)
    (flat_linearization hs.flatLift_regular hus.flat hF)
  · filter_upwards [h,hu,h0.eventually_nhds] with t ht hut h0t
    exact connection_dual ht h0t hut
  · intro v e
    exact ((hs.flatLift_regular v).jet_diff e).neg

/-- Applying the pointwise theorem throughout an open coordinate domain. -/
theorem hE_harmonicOn {V : Set B} (hV : IsOpen V)
    (h : ∀ t ∈ V, C.AdaptedAt t)
    (hu : ∀ t ∈ V, C.HiggsFlatAt t)
    (hF : ∀ t ∈ V, ∀ v w, ∀ᶠ z in 𝓝 (0:E), curvature C.flatLift v w (t,z) = 0)
    (hG : ∀ t ∈ V, HiggsAt (part01 C.H) C.T t) :
    ∀ t ∈ V, C.HarmonicAt t := by
  intro t ht
  exact hE_harmonic ((hV.eventually_mem ht).mono h)
    ((hV.eventually_mem ht).mono hu) (hF t ht) (hG t ht)


end Chart

end NonlinearBKNMorphism.HarmonicMetric
