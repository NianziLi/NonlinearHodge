import NonlinearBKNMorphism.Geometry.Energy.MarkedHiggsDescent
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
Li–Sheng, arXiv 2602.13838v3, Joint moduli spaces of stable Higgs
bundles, near line 2749, the fixed-curve deformation step used in
Lemma 6.24, citing CTW25 Proposition 7.4.

The local relative structure is the integrable principal Dolbeault
structure on the fixed curve. Its horizontal graph and its dual Higgs
tensor are treated before taking the ε coefficients. Arbitrary smooth
splittings of a marked lift are allowed by MarkedHiggsDescent.

Here β measures the affine displacement of the principal Dolbeault
operator itself. The conversion to the configuration coordinate 2iβ
is proved in normalized_closed. The proof applies to every holomorphic
Higgs pair and hence to the stable pairs under consideration.
-/

noncomputable section

open Complex LieAlgebra Filter Set
open scoped Topology ContDiff Classical

namespace ComplexFiberBundle.Geometry.Energy.HiggsJets

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : CurveAtlas X ι} {C : GroupFrame G L n} {P : Principal C j Y}
  {H : FixedPair P}

/-- The vertical Dolbeault velocity of a local section sᵢf, in the
identity chart translated to the point f(z). -/
def verticalVelocity (C : GroupFrame G L n) (f : ℂ → G) (z : ℂ) : L :=
  C.B.equivFun.symm (fun k => dscalar (fun w => C.c ((f z)⁻¹ * f w) k) z)

/-- A principal Dolbeault operator on section jets. Its symbol is the
identity on vertical velocities. Constant right translations act by
inverse adjoint transport. The value at the reference horizontal lift
obeys the global adjoint (0,1)-form law. -/
structure PrincipalOperator (P : Principal C j Y) where
  run : ι → ℂ → G → L → L
  symbol : ∀ i z g v, run i z g v = v + run i z g 0
  right : ∀ i z g h, run i z (g * h) 0 = C.Ad h⁻¹ (run i z g 0)
  regular : GlobalForm P star (fun i z => run i z 1 0)

namespace PrincipalOperator

variable (D : PrincipalOperator P)

def coeff : Table ι L := fun i z => D.run i z 1 0

theorem on_point (i : ι) (z : ℂ) (g : G) (v : L) :
    D.run i z g v = v + C.Ad g⁻¹ (D.coeff i z) := by
  have h := D.right i z 1 g
  rw [one_mul] at h
  rw [D.symbol i z g v, h]
  rfl

theorem on_section (i : ι) (z : ℂ) (f : ℂ → G) :
    D.run i z (f z) (verticalVelocity C f z) =
      verticalVelocity C f z + C.Ad (f z)⁻¹ (D.coeff i z) := D.on_point _ _ _ _

def build (P : Principal C j Y) (b : Table ι L) (hb : GlobalForm P star b) :
    PrincipalOperator P where
  run := fun i z g v => v + C.Ad g⁻¹ (b i z)
  symbol := by
    intro i z g v
    rw [zero_add]
  right := by
    intro i z g h
    simp only [zero_add, mul_inv_rev, C.Ad_mul]
  regular := by
    simp only [zero_add, inv_one, C.Ad_one]
    exact hb

theorem coeff_build (P : Principal C j Y) (b : Table ι L) (hb : GlobalForm P star b) :
    (build P b hb).coeff = b := by
  funext i z
  simp only [coeff, build, zero_add, inv_one, C.Ad_one]

theorem ext {D E : PrincipalOperator P} (h : D.coeff = E.coeff) : D = E := by
  have e : D.run = E.run := by
    funext i z g v
    rw [D.on_point, E.on_point, h]
  cases D with
  | mk a b c d =>
    cases E with
    | mk f g k m =>
      change a = f at e
      subst f
      rfl

/-- The affine chart is a bijection with all smooth adjoint (0,1)-forms. -/
theorem affine_coordinates (P : Principal C j Y) (b : Table ι L)
    (hb : GlobalForm P star b) : ∃! D : PrincipalOperator P, D.coeff = b := by
  refine ⟨build P b hb, coeff_build P b hb, ?_⟩
  intro E hE
  exact ext (hE.trans (coeff_build P b hb).symm)

end PrincipalOperator

/-- Spatial real directional derivatives of a scalar chart coefficient. -/
def spatial : List ℂ → (ℂ → ℂ) → ℂ → ℂ
  | [] => fun f z => f z
  | a :: ds => fun f z => fderiv ℝ (spatial ds f) z a

/-- Differentiation in the smooth section topology. The seminorms are
uniform norms on compact subpatches of spatial derivatives of all
scalar components. -/
def HasSectionDeriv (j : CurveAtlas X ι) (a : ℝ → Table ι L)
    (v : Table ι L) (t : ℝ) : Prop :=
  ∀ i (K : Set ℂ), IsCompact K → K ⊆ (j.e i).target →
    ∀ (ds : List ℂ) (l : L →ₗ[ℂ] ℂ),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[≠] t, ∀ z ∈ K,
        dist (slope (fun r => spatial ds (fun w => l (a r i w)) z) t s)
          (spatial ds (fun w => l (v i w)) z) < ε

theorem fixed_test {a : ℝ → Table ι L} {v : Table ι L} {t : ℝ}
    (h : HasSectionDeriv j a v t) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (ds : List ℂ) (l : L →ₗ[ℂ] ℂ) :
    HasDerivAt (fun s => spatial ds (fun w => l (a s i w)) z)
      (spatial ds (fun w => l (v i w)) z) t := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hsub : ({z} : Set ℂ) ⊆ (j.e i).target := Set.singleton_subset_iff.mpr hz
  have k := h i {z} isCompact_singleton hsub ds l ε hε
  exact k.mono (fun _ hs => hs z rfl)

theorem section_deriv_unique {a : ℝ → Table ι L} {v w : Table ι L} {t : ℝ}
    (hv : Off j v) (hw : Off j w)
    (dv : HasSectionDeriv j a v t) (dw : HasSectionDeriv j a w t) : v = w := by
  funext i z
  by_cases hz : z ∈ (j.e i).target
  · apply separate
    intro l
    exact (fixed_test dv i z hz [] l).unique (fixed_test dw i z hz [] l)
  · rw [hv i z hz, hw i z hz]

theorem time_sum (f : Fin n → ℝ → ℂ) (b : Fin n → ℂ)
    (h : ∀ k, HasDerivAt (f k) (b k) 0) (s : Finset (Fin n)) :
    HasDerivAt (fun t => ∑ k ∈ s, f k t) (∑ k ∈ s, b k) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply hasDerivAt_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k).add ih

/-- In the principal affine chart the term involving the Higgs
velocity in the derivative of the bracket vanishes at the origin. -/
theorem bracket_derivative (B : Module.Basis (Fin n) ℂ L)
    {a f : ℝ → Table ι L} {b q : Table ι L}
    (ha0 : a 0 = 0) (ha : HasSectionDeriv j a b 0) (hf : HasSectionDeriv j f q 0)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => l ⁅a t i z, f t i z⁆) (l ⁅b i z, f 0 i z⁆) (0 : ℝ) := by
  have e (x y : L) : l ⁅x, y⁆ = ∑ k, B.coord k x * l ⁅B k, y⁆ :=
    basis_eval B (rightTest l y) x
  have he : (fun t => l ⁅a t i z, f t i z⁆) =
      fun t => ∑ k, B.coord k (a t i z) * l ⁅B k, f t i z⁆ := by
    funext t
    exact e _ _
  rw [he, e (b i z) (f 0 i z)]
  refine time_sum (fun k t => B.coord k (a t i z) * l ⁅B k, f t i z⁆)
    (fun k => B.coord k (b i z) * l ⁅B k, f 0 i z⁆) ?_ Finset.univ
  intro k
  have hd := (fixed_test ha i z hz [] (B.coord k)).mul
    (fixed_test hf i z hz [] (l.comp (ad ℂ L (B k))))
  simp only [spatial, ha0, Pi.zero_apply, map_zero, zero_mul, add_zero] at hd
  exact hd

/-- Successive derivatives of the curve of smooth sections exist in
the smooth section topology throughout the parameter neighborhood. -/
def SmoothSections (P : Principal C j Y) (r : ℂ → ℂ) (U : Set ℝ)
    (a : ℝ → Table ι L) : Prop :=
  ∃ d : ℕ → ℝ → Table ι L, d 0 = a ∧
    ∀ k t, t ∈ U → GlobalForm P r (d k t) ∧
      HasSectionDeriv j (d k) (d (k + 1) t) t

theorem smooth_velocity {r : ℂ → ℂ} {U : Set ℝ} {a : ℝ → Table ι L}
    (h : SmoothSections P r U a) (h0 : 0 ∈ U) :
    ∃ v : Table ι L, GlobalForm P r v ∧ HasSectionDeriv j a v 0 := by
  obtain ⟨d, hd, k⟩ := h
  refine ⟨d 1 0, (k 1 0 h0).1, ?_⟩
  rw [← hd]
  exact (k 0 0 h0).2

/-- A genuine smooth family through the given pair over the fixed
complex curve. The nonlinear Higgs equation holds at every time. -/
structure SmoothFamily (H : FixedPair P) where
  domain : Set ℝ
  around : domain ∈ 𝓝 (0 : ℝ)
  conn : ℝ → PrincipalOperator P
  higgs : ℝ → Table ι L
  conn0 : (conn 0).coeff = 0
  higgs0 : higgs 0 = H.phi
  connSmooth : SmoothSections P star domain (fun t => (conn t).coeff)
  higgsSmooth : SmoothSections P id domain higgs
  solves : ∀ t, t ∈ domain → ∀ x i, x ∈ (j.e i).source →
    DbarAt (higgs t i) (j.e i x)
      (-⁅(conn t).coeff i (j.e i x), higgs t i (j.e i x)⁆)

/-- Affine derivative of the principal Dolbeault operator, using the
coordinate bijection PrincipalOperator.affine_coordinates. -/
def HasOperatorDeriv (a : ℝ → PrincipalOperator P) (b : Table ι L) (t : ℝ) : Prop :=
  HasSectionDeriv j (fun s => (a s).coeff) b t

/-- Differentiate the actual holomorphicity equation. Spatial
differentiation commutes with this first section derivative by the
compact-subpatch convergence defining HasSectionDeriv. -/
theorem velocity_closed (p : SmoothFamily H) {b q : Table ι L}
    (hq : GlobalForm P id q) (db : HasOperatorDeriv p.conn b 0)
    (dq : HasSectionDeriv j p.higgs q 0) (x : X) (i : ι) (hx : x ∈ (j.e i).source) :
    DbarAt (q i) (j.e i x) (-⁅b i (j.e i x), H.phi i (j.e i x)⁆) := by
  intro l
  let z := j.e i x
  have hz : z ∈ (j.e i).target := (j.e i).map_source hx
  let f (t : ℝ) (w : ℂ) := l (p.higgs t i w)
  let v (w : ℂ) := l (q i w)
  let k (t : ℝ) := l ⁅(p.conn t).coeff i z, p.higgs t i z⁆
  let k' := l ⁅b i z, H.phi i z⁆
  have hk : HasDerivAt k k' (0 : ℝ) := by
    have h := bracket_derivative C.B (a := fun t => (p.conn t).coeff)
      p.conn0 db dq i z hz l
    rw [p.higgs0] at h
    exact h
  have h1 : HasDerivAt (fun t => fderiv ℝ (f t) z 1)
      (fderiv ℝ v z 1) (0 : ℝ) := fixed_test dq i z hz [1] l
  have hi : HasDerivAt (fun t => fderiv ℝ (f t) z I)
      (fderiv ℝ v z I) (0 : ℝ) := fixed_test dq i z hz [I] l
  have ci : HasDerivAt (fun _ : ℝ => I) 0 (0 : ℝ) := by apply hasDerivAt_const
  have c2 : HasDerivAt (fun _ : ℝ => (2 : ℂ)) 0 (0 : ℝ) := by apply hasDerivAt_const
  have hr : HasDerivAt (fun t => I * (fderiv ℝ (f t) z 1 - 2 * (-k t)))
      (I * (fderiv ℝ v z 1 - 2 * (-k'))) (0 : ℝ) := by
    have hprod := ci.mul (h1.sub (c2.mul hk.neg))
    simp only [zero_mul, zero_add] at hprod
    exact hprod
  have eq : (fun t => fderiv ℝ (f t) z I) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => I * (fderiv ℝ (f t) z 1 - 2 * (-k t))) := by
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ p.domain := p.around
    refine hnear.mono ?_
    intro t ht
    obtain ⟨D, hD, eD⟩ := p.solves t ht x i hx l
    have hd : HasFDerivAt (f t) D z := hD
    change fderiv ℝ (f t) z I = I * (fderiv ℝ (f t) z 1 - 2 * (-k t))
    rw [hd.fderiv]
    rw [map_neg] at eD
    exact eD
  have hv : DifferentiableAt ℝ v z :=
    ((hq.regular x).smooth i hx l).differentiableAt (by simp)
  rw [map_neg]
  exact ⟨fderiv ℝ v z, hv.hasFDerivAt, hi.unique (hr.congr_of_eventuallyEq eq)⟩

def IsFirstJet (p : SmoothFamily H) (Q : Deformation H) : Prop :=
  HasOperatorDeriv p.conn (coefficients Q).val.1 0 ∧
    HasSectionDeriv j p.higgs (coefficients Q).val.2 0

/-- The two velocities determine a unique integrable dual principal
structure and dual Higgs field in the smooth splitting of the family. -/
theorem family_first_jet (p : SmoothFamily H) : ∃! Q : Deformation H, IsFirstJet p Q := by
  have h0 : (0 : ℝ) ∈ p.domain := mem_of_mem_nhds p.around
  obtain ⟨b, hb, db⟩ := smooth_velocity p.connSmooth h0
  obtain ⟨q, hq, dq⟩ := smooth_velocity p.higgsSmooth h0
  let v : Cycle H :=
    ⟨(b, q), hb.off, hq.off,
      fun x => ⟨hb.regular x, hq.regular x, velocity_closed p hq db dq x⟩⟩
  refine ⟨assemble v, ?_, ?_⟩
  · simp only [IsFirstJet, coefficients_assemble]
    exact ⟨db, dq⟩
  · intro Q hQ
    apply coefficients_injective
    rw [coefficients_assemble]
    apply cycle_ext
    apply Prod.ext
    · exact section_deriv_unique (coefficients Q).offB hb.off hQ.1 db
    · exact section_deriv_unique (coefficients Q).offF hq.off hQ.2 dq

/-- Fixed-curve first-order Higgs deformations with marked special
fiber. The equivalence is characterized on representatives and takes
the first jet of each smooth fixed-curve family to its two affine
velocities. The final assertion also gives the identification for
arbitrary smooth descent presentations on a compact Hausdorff curve. -/
theorem fixedCurveDolbeaultJets (H : FixedPair P) :
    (∀ b : Table ι L, GlobalForm P star b →
      ∃! D : PrincipalOperator P, D.coeff = b) ∧
    (∀ g : IdentityGauge P, ∃! u : ZeroForm P, g = expGauge u) ∧
    (∀ (Q : Deformation H) (g : IdentityGauge P), ∃! R : Deformation H, Pulls g Q R) ∧
    (∀ (Q : Deformation H) (u : ZeroForm P),
      Pulls (expGauge u) Q (shift Q u) ∧
      (coefficients (shift Q u)).val.1 = (coefficients Q).val.1 + dZero P u.val ∧
      (coefficients (shift Q u)).val.2 =
        (coefficients Q).val.2 + (fun i z => ⁅H.phi i z, u.val i z⁆)) ∧
    (∀ Q R : Deformation H,
      GaugeRelated Q R ↔ ∃ u : ZeroForm P,
        (coefficients R).val = (coefficients Q).val + boundary H u.val) ∧
    (∃ e : Quotient (gaugeSetoid H) ≃ Quotient (dolbeaultSetoid H),
      (∀ Q : Deformation H, e (Quotient.mk (gaugeSetoid H) Q) =
        Quotient.mk (dolbeaultSetoid H) (coefficients Q)) ∧
      ∀ p : SmoothFamily H, ∃! Q : Deformation H,
        HasOperatorDeriv p.conn (coefficients Q).val.1 0 ∧
        HasSectionDeriv j p.higgs (coefficients Q).val.2 0 ∧
        e (Quotient.mk (gaugeSetoid H) Q) =
          Quotient.mk (dolbeaultSetoid H) (coefficients Q)) ∧
    (∀ [T2Space X] [CompactSpace X],
      (∀ Q : Marked H, ∃ v : Cycle H, Represents Q v) ∧
      (∀ (Q R : Marked H) (v w : Cycle H), Represents Q v → Represents R w →
        (Isomorphic Q R ↔ Homologous v w)) ∧
      ∃ e : Quotient (markedSetoid H) ≃ Quotient (dolbeaultSetoid H),
        (∀ (Q : Marked H) (v : Cycle H), Represents Q v →
          e (Quotient.mk (markedSetoid H) Q) = Quotient.mk (dolbeaultSetoid H) v) ∧
        ∀ p : SmoothFamily H, ∃! Q : Deformation H,
          HasOperatorDeriv p.conn (coefficients Q).val.1 0 ∧
          HasSectionDeriv j p.higgs (coefficients Q).val.2 0 ∧
          e (Quotient.mk (markedSetoid H) (constantLift Q)) =
            Quotient.mk (dolbeaultSetoid H) (coefficients Q)) := by
  refine ⟨PrincipalOperator.affine_coordinates P, gauge_exponential,
    fun Q g => gauge_action Q g, ?_, ?_, ?_, ?_⟩
  · intro Q u
    refine ⟨pulls_shift Q u, ?_, ?_⟩
    · rw [coeff_shift]
      rfl
    · rw [coeff_shift]
      rfl
  · intro Q R
    exact (gauge_iff Q R).trans (homologous_iff _ _)
  · refine ⟨classification H, fun _ => rfl, ?_⟩
    intro p
    obtain ⟨Q, hQ, unique⟩ := family_first_jet p
    refine ⟨Q, ⟨hQ.1, hQ.2, rfl⟩, ?_⟩
    intro R hR
    exact unique R ⟨hR.1, hR.2.1⟩
  · intro ht hc
    refine ⟨fun Q => ⟨representative Q, represents_representative Q⟩,
      fun _ _ _ _ hv hw => isomorphic_iff hv hw,
      markedClassification H, marked_on_representatives, ?_⟩
    intro p
    obtain ⟨Q, hQ, unique⟩ := family_first_jet p
    refine ⟨Q, ⟨hQ.1, hQ.2, marked_on_representatives _ _ (represents_constant Q)⟩, ?_⟩
    intro R hR
    exact unique R ⟨hR.1, hR.2.1⟩

end ComplexFiberBundle.Geometry.Energy.HiggsJets

end
