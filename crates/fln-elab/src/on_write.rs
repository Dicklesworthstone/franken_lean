//! A value that its copies share until one of them is changed.
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

/// Copying costs one count. The first change to a copy that is still shared copies the value.
#[derive(Debug, Default, PartialEq)]
pub(crate) struct OnWrite<T>(Arc<T>);

impl<T> OnWrite<T> {
    pub(crate) fn new(value: T) -> Self {
        Self(Arc::new(value))
    }

    /// Whether both are still the same copy, and so equal.
    pub(crate) fn is_shared_with(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl<T: Clone> OnWrite<T> {
    pub(crate) fn into_inner(self) -> T {
        Arc::unwrap_or_clone(self.0)
    }
}

impl<T> Clone for OnWrite<T> {
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl<T> Deref for OnWrite<T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Clone> DerefMut for OnWrite<T> {
    fn deref_mut(&mut self) -> &mut T {
        Arc::make_mut(&mut self.0)
    }
}

#[cfg(test)]
mod tests {
    use super::OnWrite;

    #[test]
    fn a_change_shows_in_one_copy_only() {
        let mut first = OnWrite::new(vec![1, 2]);
        let second = first.clone();
        assert!(std::ptr::eq(&*first, &*second), "a copy shares the value");
        first.push(3);
        assert_eq!((first.len(), second.len()), (3, 2));
        assert!(!first.is_shared_with(&second));
        assert_eq!(second.clone().into_inner(), [1, 2]);
        let before: *const Vec<i32> = &*first;
        first.push(4);
        assert!(
            std::ptr::eq(before, &*first),
            "an unshared value is changed in place"
        );
    }
}
