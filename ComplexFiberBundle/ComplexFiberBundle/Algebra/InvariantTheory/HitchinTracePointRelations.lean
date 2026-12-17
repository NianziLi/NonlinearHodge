import ComplexFiberBundle.Algebra.InvariantTheory.HitchinTraceRegularMatrices
import ComplexFiberBundle.Algebra.InvariantTheory.HitchinTraceAlgebraPoints

/-! # Equations satisfied by points of the localized surface trace algebra -/

noncomputable section

open Function

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {ι K J : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

local notation "Mat" => Matrix ι ι ℂ

section Values

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Gram matrix read from a family of localized trace coordinates. -/
def traceValuesGram (v : LocalizedTraceVariable K J → R) : Matrix K K R :=
  Matrix.of fun i j => v (some (.inl (i,j)))

/-- The triple trace tensor read from a family of localized trace coordinates. -/
def traceValuesTriple (v : LocalizedTraceVariable K J → R) (i j k : K) : R :=
  v (some (.inr (.inl (i,j,k))))

/-- The reconstructed product on word coordinates. -/
def traceValuesProduct (v : LocalizedTraceVariable K J → R) : (K → R) → (K → R) → K → R :=
  traceTableProduct (v none) (traceValuesGram v) (traceValuesTriple v)

/-- The reconstructed coordinates of a generator. -/
def traceValuesGenerator (v : LocalizedTraceVariable K J → R) (j : J) : K → R :=
  traceGramSolve (v none) (traceValuesGram v) (fun k => v (some (.inr (.inr (j,k)))))

/-- The left regular matrices of the recovered generators. -/
def traceValuesRegular (v : LocalizedTraceVariable K J → R) (j : J) : Matrix K K R :=
  traceTableLeftMatrix (v none) (traceValuesGram v) (traceValuesTriple v) (traceValuesGenerator v j)

/-- The left regular value of a word. -/
def traceValuesRegularWord (v : LocalizedTraceVariable K J → R) : FreeMonoid J →* Matrix K K R :=
  FreeMonoid.lift (traceValuesRegular v)

theorem map_traceValuesGram (f : R →+* S) (v : LocalizedTraceVariable K J → R) :
    f.mapMatrix (traceValuesGram v) = traceValuesGram (f ∘ v) := rfl

theorem map_traceValuesProduct (f : R →+* S) (v : LocalizedTraceVariable K J → R) (a b : K → R) :
    f ∘ traceValuesProduct v a b = traceValuesProduct (f ∘ v) (f ∘ a) (f ∘ b) :=
  funext (map_traceTableProduct f _ _ _ _ _)

theorem map_traceValuesGenerator (f : R →+* S) (v : LocalizedTraceVariable K J → R) (j : J) :
    f ∘ traceValuesGenerator v j = traceValuesGenerator (f ∘ v) j :=
  funext (map_traceGramSolve f _ _ _)

theorem map_traceValuesRegular (f : R →+* S) (v : LocalizedTraceVariable K J → R) (j : J) :
    f.mapMatrix (traceValuesRegular v j) = traceValuesRegular (f ∘ v) j := by
  unfold traceValuesRegular
  rw [map_traceTableLeftMatrix,map_traceValuesGenerator]
  rfl

theorem map_traceValuesRegularWord (f : R →+* S) (v : LocalizedTraceVariable K J → R) (w : FreeMonoid J) :
    f.mapMatrix (traceValuesRegularWord v w) = traceValuesRegularWord (f ∘ v) w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp only [map_one]
  | of j => exact map_traceValuesRegular f v j
  | mul s t hs ht => simp only [map_mul,hs,ht]

/-- The identities in the localized trace algebra used to realize a
surface character by determinant-one matrices. -/
structure SurfaceTraceTableIdentities {g : ℕ}
    (frame : K → FreeMonoid (Fin g × Bool)) (size : ℕ)
    (v : LocalizedTraceVariable K (Fin g × Bool) → R) : Prop where
  inverse_det : (traceValuesGram v).det * v none = 1
  assoc : ∀ a b c : K → R,
    traceValuesProduct v (traceValuesProduct v a b) c =
      traceValuesProduct v a (traceValuesProduct v b c)
  regular_det : ∀ j, (traceValuesRegular v j).det = 1
  relator : matrixAdjugateRelator (traceValuesRegular v) (List.finRange g) = 1
  regular_trace : ∀ coordinate w, localizedTraceVariableWord frame coordinate = some w →
    (traceValuesRegularWord v w).trace = (size : R) * v coordinate

theorem SurfaceTraceTableIdentities.map {g : ℕ} {frame : K → FreeMonoid (Fin g × Bool)}
    {size : ℕ} {v : LocalizedTraceVariable K (Fin g × Bool) → R}
    (h : SurfaceTraceTableIdentities frame size v) (f : R →+* S) (onto : Surjective f) :
    SurfaceTraceTableIdentities frame size (f ∘ v) := by
  constructor
  · have eq := congrArg f h.inverse_det
    simpa only [map_mul,map_one,RingHom.map_det,map_traceValuesGram,Function.comp_apply] using eq
  · intro a b c
    let lift (z : K → S) := surjInv onto ∘ z
    have back (z : K → S) : f ∘ lift z = z := funext fun i => rightInverse_surjInv onto (z i)
    have eq := congrArg (fun z : K → R => f ∘ z) (h.assoc (lift a) (lift b) (lift c))
    simpa only [map_traceValuesProduct,back] using eq
  · intro j
    have eq := congrArg f (h.regular_det j)
    simpa only [map_one,RingHom.map_det,map_traceValuesRegular] using eq
  · have eq := congrArg f.mapMatrix h.relator
    simpa only [map_one,map_matrixAdjugateRelator,map_traceValuesRegular] using eq
  · intro i w hi
    have eq := congrArg f (h.regular_trace i w hi)
    rw [AddMonoidHom.map_trace] at eq
    change (f.mapMatrix (traceValuesRegularWord v w)).trace = f ((size : R) * v i) at eq
    rw [map_traceValuesRegularWord,map_mul,map_natCast] at eq
    exact eq

end Values

section Realized

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable [Nonempty K] [Nonempty ι] {g : ℕ}

local notation "Gen" => Fin g × Bool
local notation "H" => determinantOneMatrixUnits ι
local notation "Rep" => RepresentedSurface g H

omit [Nonempty ι] in
set_option maxHeartbeats 1900000 in
/-- Word trace coordinates of actual surface representations satisfy
the reconstructed multiplication and left regular equations. -/
theorem surfaceTraceTableIdentities_of_rep
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen) (u : Rep)
    (h : (wordTraceData frame (representedSurface_matrices u)).1.1.det ≠ 0) :
    SurfaceTraceTableIdentities frame (Fintype.card ι)
      (localizedTraceVariableValue (wordTraceData frame (representedSurface_matrices u))) := by
  let tuple := representedSurface_matrices u
  let d := wordTraceData frame tuple
  let v := localizedTraceVariableValue d
  let E := wordFrameEvaluation b (matrixWordValue tuple ∘ frame) h
  let e := b.equivFun.symm.trans E
  have prod (a c : K → ℂ) : e (traceValuesProduct v a c) = e a * e c := by
    change E (b.equivFun.symm (traceTableProduct d.1.1.det⁻¹ d.1.1 d.1.2 a c)) = _
    rw [traceTableProduct_coordinates b _ h]
    exact (wordTraceData_reconstructs b frame tuple h).1 _ _
  have gen (j : Gen) : e (traceValuesGenerator v j) = tuple j := by
    change E (b.equivFun.symm (traceGramSolve d.1.1.det⁻¹ d.1.1 (d.2 j))) = _
    rw [traceGramSolve_eq_inverse _ h]
    exact (wordTraceData_reconstructs b frame tuple h).2 j
  let L := matrixLeftRegularHom e
  have regular (j : Gen) : traceValuesRegular v j = L (tuple j) := by
    rw [← gen j]
    exact (matrixLeftRegularHom_eq_traceTableLeftMatrix e _ _ _ prod _).symm
  have word (w : FreeMonoid Gen) : traceValuesRegularWord v w = L (matrixWordValue tuple w) := by
    induction w using FreeMonoid.inductionOn with
    | one => simp only [map_one]
    | of j => simpa only [traceValuesRegularWord,FreeMonoid.lift_eval_of,matrixWordValue_of] using regular j
    | mul a c ha hc => simp only [map_mul,ha,hc]
  have matrixEquations := (exists_representedSurface_iff_matrixEquations tuple).mp ⟨u,fun _ => rfl⟩
  have detRegular (j : Gen) : (traceValuesRegular v j).det = 1 := by
    rw [regular,det_matrixLeftRegularHom,matrixEquations.1 j,one_pow]
  refine ⟨?_,?_,detRegular,?_,?_⟩
  · exact mul_inv_cancel₀ h
  · intro a b c
    apply e.injective
    change e (traceValuesProduct v (traceValuesProduct v a b) c) =
      e (traceValuesProduct v a (traceValuesProduct v b c))
    simp only [prod,mul_assoc]
  · have eq := matrixLeftRegularHom_relator e tuple (fun j => ((u.val j).val).isUnit)
      (fun j => (congrArg Matrix.det (regular j)).symm.trans (detRegular j)) (List.finRange g)
    rw [matrixEquations.2,map_one] at eq
    rw [show traceValuesRegular v = fun j => L (tuple j) from funext regular]
    exact eq.symm
  · intro i w hi
    rw [word,trace_matrixLeftRegularHom]
    have eq := localizedTraceVariableValue_eq_wordTrace frame tuple i
    rw [hi] at eq
    exact (congrArg (fun z : ℂ => (Fintype.card ι : ℂ) * z) eq).symm

omit [Nonempty K] in
/-- Identities of reconstructed tables can be checked on the points of
a function algebra. -/
theorem SurfaceTraceTableIdentities.of_functionAlgebra {X : Type*}
    {A : Subalgebra ℂ (X → ℂ)} {frame : K → FreeMonoid Gen} {size : ℕ}
    (v : LocalizedTraceVariable K Gen → A)
    (h : ∀ x, SurfaceTraceTableIdentities frame size (fun i => (v i).val x)) :
    SurfaceTraceTableIdentities frame size v := by
  let eval (x : X) : A →+* ℂ := ((Pi.evalAlgHom ℂ (fun _ : X => ℂ) x).comp A.val).toRingHom
  have atX (x : X) : SurfaceTraceTableIdentities frame size (eval x ∘ v) := h x
  constructor
  · apply Subtype.ext
    funext x
    change eval x ((traceValuesGram v).det * v none) = eval x 1
    rw [map_mul,RingHom.map_det,map_traceValuesGram,map_one]
    exact (atX x).inverse_det
  · intro a b c
    funext k
    apply Subtype.ext
    funext x
    have eq : eval x ∘ traceValuesProduct v (traceValuesProduct v a b) c =
        eval x ∘ traceValuesProduct v a (traceValuesProduct v b c) := by
      simpa only [map_traceValuesProduct] using
        (atX x).assoc (eval x ∘ a) (eval x ∘ b) (eval x ∘ c)
    exact congrFun eq k
  · intro j
    apply Subtype.ext
    funext x
    change eval x (traceValuesRegular v j).det = eval x 1
    rw [RingHom.map_det,map_traceValuesRegular,map_one]
    exact (atX x).regular_det j
  · apply Matrix.ext
    intro i j
    apply Subtype.ext
    funext x
    have eq : (eval x).mapMatrix (matrixAdjugateRelator (traceValuesRegular v) (List.finRange g)) =
        (eval x).mapMatrix (1 : Matrix K K A) := by
      simpa only [map_matrixAdjugateRelator,map_traceValuesRegular,map_one] using (atX x).relator
    exact congrArg (fun M : Matrix K K ℂ => M i j) eq
  · intro i w hi
    apply Subtype.ext
    funext x
    change eval x ((traceValuesRegularWord v w).trace) = eval x ((size : A) * v i)
    rw [AddMonoidHom.map_trace]
    change ((eval x).mapMatrix (traceValuesRegularWord v w)).trace = _
    rw [map_traceValuesRegularWord,map_mul,map_natCast]
    exact (atX x).regular_trace i w hi

/-- Evaluation at a represented point of the word-frame principal open. -/
def surfaceTracePrincipalPoint {frame : K → FreeMonoid Gen}
    (q : FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame)) :
    principalOpenFunctionAlgebra (surfaceTraceFrameDenominator (ι := ι) frame) →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) q).comp (principalOpenFunctionAlgebra _).val

/-- The finite trace values of a complex point of the localized trace algebra. -/
def surfaceTraceAlgebraPointValues (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (φ : principalOpenFunctionAlgebra (surfaceTraceFrameDenominator (ι := ι) frame) →ₐ[ℂ] ℂ) :
    LocalizedTraceVariable K Gen → ℂ :=
  fun i => φ (surfaceTraceTableGenerator b frame i)

@[simp] theorem surfaceTraceAlgebraPointValues_of_evaluation
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (q : FunctionPrincipalOpen (surfaceTraceFrameDenominator (ι := ι) frame)) :
    surfaceTraceAlgebraPointValues b frame (surfaceTracePrincipalPoint q) =
      localizedTraceVariableValue (representedSurface_traceTable frame q.val) := rfl

/-- Every complex point satisfies the same reconstruction identities
as true surface representations, by evaluation in the localized trace algebra. -/
theorem surfaceTraceAlgebraPointValues_identities
    (b : Module.Basis K ℂ Mat) (frame : K → FreeMonoid Gen)
    (φ : principalOpenFunctionAlgebra (surfaceTraceFrameDenominator (ι := ι) frame) →ₐ[ℂ] ℂ) :
    SurfaceTraceTableIdentities frame (Fintype.card ι) (surfaceTraceAlgebraPointValues b frame φ) := by
  let A := principalOpenFunctionAlgebra (surfaceTraceFrameDenominator (ι := ι) frame)
  have h : SurfaceTraceTableIdentities frame (Fintype.card ι) (surfaceTraceTableGenerator b frame) := by
    apply SurfaceTraceTableIdentities.of_functionAlgebra
    intro q
    obtain ⟨u,hu⟩ : ∃ u : Rep, HitchinSlice.orbitMk (G := H) u = q.val :=
      Quotient.inductionOn q.val fun u => ⟨u,rfl⟩
    have ht : representedSurface_traceTable frame q.val = wordTraceData frame (representedSurface_matrices u) := by
      rw [← hu,representedSurface_traceTable_orbitMk]
    have nz : (wordTraceData frame (representedSurface_matrices u)).1.1.det ≠ 0 := by
      rw [← ht,← surfaceTraceFrameDenominator_apply]
      exact q.property
    change SurfaceTraceTableIdentities frame (Fintype.card ι)
      (localizedTraceVariableValue (representedSurface_traceTable frame q.val))
    rw [ht]
    exact surfaceTraceTableIdentities_of_rep b frame u nz
  exact h.map φ.toRingHom (fun c => ⟨algebraMap ℂ A c,φ.commutes c⟩)

end Realized

end NonlinearHodge.PaperGeometry.RelativeHolonomy
